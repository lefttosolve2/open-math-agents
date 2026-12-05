import OMAStatements.S_mo_187151
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Measure.Prokhorov

namespace Mathoverflow187151

/-- Left shift `(shift x) i = x (i + 1)` on bi-infinite sequences `ℤ → α`. -/
def shift {α : Type*} (x : ℤ → α) : ℤ → α := fun i => x (i + 1)

/-- A nonempty closed two-sided shift-invariant subset of `ℤ → α`. -/
def IsSubshift {α : Type*} [TopologicalSpace α] (X : Set (ℤ → α)) : Prop :=
  IsClosed X ∧ X.Nonempty ∧ ∀ x : ℤ → α, x ∈ X ↔ shift x ∈ X

/-- The finite word `w` occurs in `x` starting at coordinate `j`. -/
def OccursAt {α : Type*} (w : List α) (x : ℤ → α) (j : ℤ) : Prop :=
  ∀ i : Fin w.length, x (j + (i.1 : ℤ)) = w.get i

/-- The finite word `w` occurs somewhere in `x`. -/
def Occurs {α : Type*} (w : List α) (x : ℤ → α) : Prop :=
  ∃ j : ℤ, OccursAt w x j

/-- The time-zero cylinder set determined by a finite word `w`. -/
def cylinder {α : Type*} (w : List α) : Set (ℤ → α) :=
  {x : ℤ → α | OccursAt w x 0}

/-- The finite word `w` is admissible (occurs at coordinate `0`) in `X`. -/
def IsAdmissible {α : Type*} (X : Set (ℤ → α)) (w : List α) : Prop :=
  ∃ x ∈ X, OccursAt w x 0

/-- Property (1): `F` enumerates nonempty forbidden words presenting `X`. -/
def IsForbiddenPresentation {α : Type*} (X : Set (ℤ → α)) (F : ℕ → List α) : Prop :=
  (∀ i : ℕ, F i ≠ []) ∧ ∀ x : ℤ → α, x ∈ X ↔ ∀ i : ℕ, ¬ Occurs (F i) x

/-- Upper approximation `X^n` forbidding only the first `n` words of `F`. -/
def upperShift {α : Type*} (F : ℕ → List α) (n : ℕ) : Set (ℤ → α) :=
  {x : ℤ → α | ∀ i < n, ¬ Occurs (F i) x}

/-- The transition `t = (u, a)` with nonempty history `u` fires at coordinate `j` of `x`. -/
def MatchesTransitionAt {α : Type*} (t : List α × α) (x : ℤ → α) (j : ℤ) : Prop :=
  t.1 ≠ [] ∧ OccursAt t.1 x (j - (t.1.length : ℤ)) ∧ x j = t.2

/-- Property (2): `T` enumerates nonempty-history transitions presenting `X` with symbol-wise
history length bound `N`. -/
def IsTransitionPresentation {α : Type*} (X : Set (ℤ → α)) (T : ℕ → List α × α)
    (N : α → ℕ) : Prop :=
  (∀ i : ℕ, (T i).1 ≠ [] ∧ (T i).1.length ≤ N (T i).2) ∧
    ∀ x : ℤ → α, x ∈ X ↔ ∀ j : ℤ, ∃ i : ℕ, MatchesTransitionAt (T i) x j

/-- Lower approximation `X_n` allowing only the first `n` transitions of `T`. -/
def lowerShift {α : Type*} (T : ℕ → List α × α) (n : ℕ) : Set (ℤ → α) :=
  {x : ℤ → α | ∀ j : ℤ, ∃ i < n, MatchesTransitionAt (T i) x j}

/-- A subshift has uniformly bounded transition memory if it possesses a transition presentation
whose history bound `N` is bounded by a single integer `M`. -/
def HasBoundedMemory {α : Type*} (X : Set (ℤ → α)) : Prop :=
  ∃ (T : ℕ → List α × α) (N : α → ℕ) (M : ℕ),
    IsTransitionPresentation X T N ∧ ∀ a : α, N a ≤ M

/-- Every coordinate `p ≥ start` of `w` is certified by a transition of `T` contained wholly
inside the prefix `w.take p`, without reference to any earlier history. -/
def IsHistoryFreeAfter {α : Type*} (T : ℕ → List α × α) (start : ℕ) (w : List α) : Prop :=
  ∀ p : Fin w.length, start ≤ p.1 →
    ∃ i : ℕ, (T i).1 ≠ [] ∧ (T i).1.length ≤ p.1 ∧
      (w.take p.1).drop (p.1 - (T i).1.length) = (T i).1 ∧ w.get p = (T i).2

/-- Property (3): any two nonempty admissible words `a, b` can be bridged by a word `u` so that
`a ++ u ++ b` is admissible and certified after `a` without further history. -/
def IsStronglyTransitionMixing {α : Type*} (X : Set (ℤ → α))
    (T : ℕ → List α × α) : Prop :=
  ∀ a b : List α, a ≠ [] → b ≠ [] → IsAdmissible X a → IsAdmissible X b →
    ∃ u : List α, IsAdmissible X (a ++ u ++ b) ∧ IsHistoryFreeAfter T a.length (a ++ u ++ b)

/-- Topological mixing of the shift on a subset `Y ⊆ ℤ → α`. -/
def IsTopologicallyMixing {α : Type*} [TopologicalSpace α] (Y : Set (ℤ → α)) : Prop :=
  ∀ U V : Set (ℤ → α), IsOpen U → IsOpen V → (Y ∩ U).Nonempty → (Y ∩ V).Nonempty →
    ∃ M : ℕ, ∀ m ≥ M, (Y ∩ U ∩ shift^[m] ⁻¹' V).Nonempty

/-- Coordinatewise clamping of symbols outside a finite alphabet `A` to a default symbol `a₀`. -/
def clampConfig {α : Type*} [DecidableEq α] (a₀ : α) (A : Finset α) (x : ℤ → α) : ℤ → α :=
  fun j => if x j ∈ A then x j else a₀

/-- Hereditary default-symbol truncation: clamping outside any finite `A` containing `a₀`
preserves `X`. -/
def IsHereditaryAt {α : Type*} [DecidableEq α] (X : Set (ℤ → α)) (a₀ : α) : Prop :=
  ∀ A : Finset α, a₀ ∈ A → ∀ x ∈ X, clampConfig a₀ A x ∈ X

/-- Birkhoff sum `∑_{k = 0}^{n - 1} φ (shift^[k] x)`. -/
noncomputable def birkhoffSum {α : Type*} (φ : (ℤ → α) → ℝ) (n : ℕ) (x : ℤ → α) : ℝ :=
  ∑ k ∈ Finset.range n, φ (shift^[k] x)

/-- Local Hölder continuity of `φ : (ℤ → α) → ℝ` on time-zero cylinders (including uniform first
variation `k = 0`). -/
def IsLocallyHolder {α : Type*} (φ : (ℤ → α) → ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : ℤ → α, x 0 = y 0 →
    ∀ k : ℕ, (∀ j : ℤ, |j| ≤ (k : ℤ) → x j = y j) → |φ x - φ y| ≤ C * θ ^ k

/-- Local Hölder continuity of `φ : (ℤ → α) → ℝ` from agreement radius `k ≥ 1` onward. -/
def IsTwoCylinderHolder {α : Type*} (φ : (ℤ → α) → ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : ℤ → α,
    ∀ k : ℕ, 1 ≤ k → (∀ j : ℤ, |j| ≤ (k : ℤ) → x j = y j) → |φ x - φ y| ≤ C * θ ^ k

/-- Uniform vanishing variation: `|φ x - φ y| → 0` uniformly as the agreement radius grows. -/
def HasUniformVanishingVariation {α : Type*} (φ : (ℤ → α) → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ x y : ℤ → α,
    (∀ j : ℤ, |j| ≤ (K : ℤ) → x j = y j) → |φ x - φ y| ≤ ε

/-- Global upper boundedness of a potential `φ`. -/
def IsBoundedAbove {α : Type*} (φ : (ℤ → α) → ℝ) : Prop :=
  ∃ M : ℝ, ∀ x : ℤ → α, φ x ≤ M

/-- Uniform one-symbol exponential summability: `φ x ≤ s (x 0)` with `∑_a exp (s a) < ∞`. -/
def IsUniformlyOneSummable {α : Type*} (φ : (ℤ → α) → ℝ) : Prop :=
  ∃ s : α → ℝ, (∀ x : ℤ → α, φ x ≤ s (x 0)) ∧ Summable (fun a : α => Real.exp (s a))

/-- Strong (finite-entropy) one-symbol exponential summability: `φ x ≤ s (x 0)` with
`∑_a exp (t * s a) < ∞` for some `t ∈ (0, 1)`, excluding `∞ - ∞` entropy-energy cancellation. -/
def IsStronglyOneSummable {α : Type*} (φ : (ℤ → α) → ℝ) : Prop :=
  ∃ s : α → ℝ, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
    (∀ x : ℤ → α, φ x ≤ s (x 0)) ∧ Summable (fun a : α => Real.exp (t * s a))

/-- One-symbol (range-1 locally constant) potential `x ↦ ψ (x 0)`. -/
def oneSymbolPotential {α : Type*} (ψ : α → ℝ) (x : ℤ → α) : ℝ := ψ (x 0)

/-- Extended-real normalized logarithm `(log z) / L` on `ENNReal`, sending `0 ↦ ⊥` and `⊤ ↦ ⊤`. -/
noncomputable def erealLogDiv (z : ENNReal) (L : ℕ) : EReal :=
  if z = 0 then ⊥ else if z = ⊤ then ⊤ else ((Real.log z.toReal / (L : ℝ) : ℝ) : EReal)

/-- Exponential growth rate `limsup_{L → ∞} (1 / L) log (Z L)` in `EReal`. -/
noncomputable def growthRate (Z : ℕ → ENNReal) : EReal :=
  Filter.limsup (fun L : ℕ => erealLogDiv (Z L) L) Filter.atTop

/-- Supremum Boltzmann weight `sup_{x ∈ Y ∩ [w]} exp (S_{|w|} φ x)` of a finite word `w`. -/
noncomputable def wordWeight {α : Type*} (Y : Set (ℤ → α)) (φ : (ℤ → α) → ℝ)
    (w : List α) : ENNReal :=
  ⨆ (x : ℤ → α) (_ : x ∈ Y) (_ : OccursAt w x 0),
    ENNReal.ofReal (Real.exp (birkhoffSum φ w.length x))

/-- Length-`L` cylinder partition function `Z_L(Y, φ)`. -/
noncomputable def wordPartition {α : Type*} (Y : Set (ℤ → α)) (φ : (ℤ → α) → ℝ)
    (L : ℕ) : ENNReal :=
  ∑' w : {w : List α // w.length = L}, wordWeight Y φ w.1

/-- Cylinder topological pressure `P_top(Y, φ)` (coinciding with classical Bowen-Walters pressure
on compact finite-alphabet subshifts). -/
noncomputable def topPressure {α : Type*} (Y : Set (ℤ → α)) (φ : (ℤ → α) → ℝ) : EReal :=
  growthRate (wordPartition Y φ)

/-- Sarig-Gurevich periodic loop partition function `Z_L(Y, φ, [a])` over `L`-periodic points in
`Y` anchored at `x 0 = a`. -/
noncomputable def gurevichPartition {α : Type*} (Y : Set (ℤ → α)) (φ : (ℤ → α) → ℝ)
    (a : α) (L : ℕ) : ENNReal :=
  ∑' x : {x : ℤ → α // x ∈ Y ∧ shift^[L] x = x ∧ x 0 = a},
    ENNReal.ofReal (Real.exp (birkhoffSum φ L x.1))

/-- Periodic Gurevich pressure anchored at the 1-cylinder `[a]`. -/
noncomputable def gurevichPressureAt {α : Type*} (Y : Set (ℤ → α)) (φ : (ℤ → α) → ℝ)
    (a : α) : EReal :=
  growthRate (gurevichPartition Y φ a)

/-- Periodic Gurevich pressure `sup_a P_G(Y, φ, [a])`. -/
noncomputable def gurevichPressure {α : Type*} (Y : Set (ℤ → α)) (φ : (ℤ → α) → ℝ) : EReal :=
  ⨆ a : α, gurevichPressureAt Y φ a

/-- Non-periodic cylinder-return partition function summing over `L`-words starting at `a` that
possess an orbit in `Y` returning to `a` at time `L`. -/
noncomputable def returnPartition {α : Type*} (Y : Set (ℤ → α)) (φ : (ℤ → α) → ℝ)
    (a : α) (L : ℕ) : ENNReal :=
  ∑' w : {w : List α // w.length = L},
    ⨆ (x : ℤ → α) (_ : x ∈ Y) (_ : OccursAt w.1 x 0) (_ : x 0 = a) (_ : x (L : ℤ) = a),
      ENNReal.ofReal (Real.exp (birkhoffSum φ L x))

/-- Cylinder-return Gurevich pressure `sup_a limsup_{L → ∞} (1 / L) log returnPartition`. -/
noncomputable def returnGurevichPressure {α : Type*} (Y : Set (ℤ → α))
    (φ : (ℤ → α) → ℝ) : EReal :=
  ⨆ a : α, growthRate (returnPartition Y φ a)

/-- Past-conditioned length-`L` future partition function given the past `x j` (`j ≤ 0`). -/
noncomputable def futurePartition {α : Type*} (Y : Set (ℤ → α)) (φ : (ℤ → α) → ℝ)
    (x : ℤ → α) (L : ℕ) : ENNReal :=
  ∑' w : {w : List α // w.length = L},
    ⨆ (y : ℤ → α) (_ : y ∈ Y) (_ : ∀ j : ℤ, j ≤ 0 → y j = x j) (_ : OccursAt w.1 y 1),
      ENNReal.ofReal (Real.exp (birkhoffSum φ L (shift y)))

/-- Kempton's past-conditioned future pressure along the left-infinite history of `x`. -/
noncomputable def conditionedFuturePressure {α : Type*} (Y : Set (ℤ → α)) (φ : (ℤ → α) → ℝ)
    (x : ℤ → α) : EReal :=
  growthRate (futurePartition Y φ x)

/-- Shift-invariant Borel probability measure supported on `X`. -/
def IsShiftInvariantProb {α : Type*} [MeasurableSpace α] (X : Set (ℤ → α))
    (μ : MeasureTheory.Measure (ℤ → α)) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧ μ Xᶜ = 0 ∧ MeasureTheory.Measure.map shift μ = μ

/-- Length-`L` Shannon cylinder entropy `H_μ(L) = ∑_{|w| = L} -μ([w]) log μ([w])`. -/
noncomputable def blockEntropy {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure (ℤ → α)) (L : ℕ) : ENNReal :=
  ∑' w : {w : List α // w.length = L},
    ENNReal.ofReal (Real.negMulLog (μ.real (cylinder w.1)))

/-- Kolmogorov-Sinai measure-theoretic shift entropy `inf_{L ≥ 1} H_μ(L) / L`. -/
noncomputable def ksEntropy {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure (ℤ → α)) : ENNReal :=
  ⨅ L : {L : ℕ // 0 < L}, blockEntropy μ L.1 / (L.1 : ENNReal)

/-- Variational pressure `sup_{μ ∈ M_σ(X), φ ∈ L^1(μ)} (h_μ(σ) + ∫ φ dμ)`. -/
noncomputable def variationalPressure {α : Type*} [MeasurableSpace α] (X : Set (ℤ → α))
    (φ : (ℤ → α) → ℝ) : EReal :=
  ⨆ (μ : MeasureTheory.Measure (ℤ → α))
    (_ : IsShiftInvariantProb X μ ∧ MeasureTheory.Integrable φ μ),
    (ksEntropy μ).toEReal + ((∫ x, φ x ∂μ : ℝ) : EReal)

/-- An invariant Borel probability measure on `X` attaining the variational pressure. -/
def IsEquilibriumState {α : Type*} [MeasurableSpace α] (X : Set (ℤ → α))
    (φ : (ℤ → α) → ℝ) (μ : MeasureTheory.Measure (ℤ → α)) : Prop :=
  IsShiftInvariantProb X μ ∧ MeasureTheory.Integrable φ μ ∧
    (ksEntropy μ).toEReal + ((∫ x, φ x ∂μ : ℝ) : EReal) = variationalPressure X φ

/-- The non-Markov renewal-spacing subshift on `ℕ`: every positive symbol `m` must be immediately
preceded by at least `m` zeros. -/
def renewalShift : Set (ℤ → ℕ) :=
  {x : ℤ → ℕ | ∀ j : ℤ, 0 < x j → ∀ d : ℕ, 1 ≤ d → d ≤ x j → x (j - (d : ℤ)) = 0}

/-- Alphabet-`{0, ..., M}` compact finite-type truncation of `renewalShift`. -/
def renewalTrunc (M : ℕ) : Set (ℤ → ℕ) :=
  {x ∈ renewalShift | ∀ j : ℤ, x j ≤ M}

/-- Canonical symbol-wise history length bound `N(0) = 1`, `N(m) = m` (`m ≥ 1`) for
`renewalShift`. -/
def renewalMemory (a : ℕ) : ℕ := if a = 0 then 1 else a

/-- Canonical enumeration of minimal forbidden words `(c + 1) :: 0^d ++ [m + 1]` (`d ≤ m`) of
`renewalShift`. -/
def renewalForbidden (i : ℕ) : List ℕ :=
  let p := i.unpair
  let q := p.2.unpair
  let m := q.1
  let d := min q.2 m
  (p.1 + 1) :: (List.replicate d 0 ++ [m + 1])

/-- Canonical enumeration of allowed transitions `([a], 0)` and `(0^(m + 1), m + 1)` of
`renewalShift`. -/
def renewalTransition (i : ℕ) : List ℕ × ℕ :=
  if i % 2 = 0 then ([i / 2], 0) else (List.replicate (i / 2 + 1) 0, i / 2 + 1)

/-- Two-block locally constant diagnostic potential on `ℤ → ℕ` realizing the full finite
upper-lower pressure gap cone. -/
def diagPotential (c γ B : ℝ) (x : ℤ → ℕ) : ℝ :=
  if x 0 = 0 then c
  else if x (-1) = x 0 then c + B
  else c - (x 0 : ℝ) * γ

/-- One-symbol logarithmic potential `ψ_s(0) = 0`, `ψ_s(m) = -s log (1 + m)` on `ℤ → ℕ`. -/
noncomputable def powerDecayPotential (s : ℝ) (x : ℤ → ℕ) : ℝ :=
  if x 0 = 0 then 0 else -s * Real.log (1 + (x 0 : ℝ))

/-- Countable alphabet `{0, 1} ⊔ {c_m : m ∈ ℕ}` for the 3-adic cascade subshift. -/
inductive CascadeSym : Type
  | zero : CascadeSym
  | one : CascadeSym
  | level : ℕ → CascadeSym

/-- Admissibility predicate for the length-`3^(m + 2)` history `w` preceding `CascadeSym.level m`:
either some `level r` with `r ≥ m + 1` occurs in `w`, or `w` contains at least `3^(m + 1)` copies
of `zero`. -/
def cascadeWindowValid (m : ℕ) (w : List CascadeSym) : Prop :=
  w.length = 3 ^ (m + 2) ∧
    ((∃ r : ℕ, m + 1 ≤ r ∧ CascadeSym.level r ∈ w) ∨
      3 ^ (m + 1) ≤ w.countP (fun s => match s with | .zero => true | _ => false))

/-- The non-Markov 3-adic odometer cascade subshift on `CascadeSym`. -/
def cascadeShift : Set (ℤ → CascadeSym) :=
  {x : ℤ → CascadeSym | ∀ j : ℤ, ∀ m : ℕ, x j = CascadeSym.level m →
    cascadeWindowValid m
      ((List.range (3 ^ (m + 2))).map (fun k => x (j - ((3 ^ (m + 2) - k : ℕ) : ℤ))))}

/-- Finite-level compact truncation of `cascadeShift` allowing only `zero`, `one`, and `level r`
with `r < M`. -/
def cascadeTrunc (M : ℕ) : Set (ℤ → CascadeSym) :=
  {x ∈ cascadeShift | ∀ j : ℤ, ∀ r : ℕ, x j = CascadeSym.level r → r < M}

/-- Symbol-wise memory bound `N(0) = N(1) = 1`, `N(level m) = 3^(m + 2)` on `cascadeShift`. -/
def cascadeMemory : CascadeSym → ℕ
  | .zero => 1
  | .one => 1
  | .level m => 3 ^ (m + 2)

/-- Canonical bijection from `ℕ` onto `CascadeSym` (`0 ↦ zero`, `1 ↦ one`, `r + 2 ↦ level r`). -/
def decodeCascadeSym : ℕ → CascadeSym
  | 0 => .zero
  | 1 => .one
  | r + 2 => .level r

/-- Total base-`b` decoding of `code : ℕ` into a length-`L` word over `CascadeSym`. -/
def decodeCascadeWord (b : ℕ) : ℕ → ℕ → List CascadeSym
  | 0, _ => []
  | L + 1, code => decodeCascadeSym (code % b) :: decodeCascadeWord b L (code / b)

/-- Canonical enumeration of nonempty forbidden words presenting `cascadeShift`. -/
def cascadeForbidden (i : ℕ) : List CascadeSym :=
  let p := i.unpair
  let m := p.1
  let w := decodeCascadeWord (m + 3) (3 ^ (m + 2)) p.2
  if Nat.ble (3 ^ (m + 1)) (w.countP (fun s => match s with | .zero => true | _ => false)) then
    List.replicate 9 .one ++ [.level 0]
  else
    w ++ [.level m]

/-- Canonical enumeration of nonempty-history transitions presenting `cascadeShift` with
symbol-wise memory bound `cascadeMemory`. -/
def cascadeTransition (i : ℕ) : List CascadeSym × CascadeSym :=
  if i % 3 = 0 then
    ([decodeCascadeSym (i / 3)], .zero)
  else if i % 3 = 1 then
    ([decodeCascadeSym (i / 3)], .one)
  else
    let p := (i / 3).unpair
    let q := p.2.unpair
    let m := p.1
    let w := decodeCascadeWord (q.1 + 1) (3 ^ (m + 2)) q.2
    if (w.any fun s => match s with | .level r => Nat.ble (m + 1) r | _ => false) ||
        Nat.ble (3 ^ (m + 1)) (w.countP (fun s => match s with | .zero => true | _ => false)) then
      (w, .level m)
    else
      ([.one], .one)

/-- One-symbol exponentially summable diagnostic potential on `cascadeShift` with reward `A` at
`level 0`, penalty `-10 * A` at `zero`, `0` at `one`, and `-(m + 2)` at `level (m + 1)`. -/
def cascadePotential (A : ℝ) (x : ℤ → CascadeSym) : ℝ :=
  match x 0 with
  | .zero => -10 * A
  | .one => 0
  | .level 0 => A
  | .level (m + 1) => -((m + 2 : ℕ) : ℝ)

section
open Finset Filter Topology MeasureTheory
open Real (exp log negMulLog)
open ENNReal (ofReal)
private abbrev dG:=@cylinder
private noncomputable abbrev dH:=@birkhoffSum
private abbrev dI:=@range
private noncomputable abbrev dJ:=@negMulLog
private abbrev dK:=@renewalShift
private abbrev dL:=@List.replicate
private abbrev dM:=@upperShift
private noncomputable abbrev dN:=@gurevichPressure
private abbrev dO:=@renewalForbidden
private abbrev dP:=@shift
private abbrev dQ:=@lowerShift
private noncomputable abbrev dR:=@gurevichPartition
private abbrev dS:=@oneSymbolPotential
private noncomputable abbrev dT:=@topPressure
private noncomputable abbrev dU:=@wordWeight
private abbrev dV:=@diagPotential
private noncomputable abbrev dW:=@blockEntropy
private abbrev dX:=@OccursAt
private noncomputable abbrev dY:=@wordPartition
private abbrev dZ:=@clampConfig
private abbrev d0:=@cascadeShift
private abbrev d3:=@cascadeTransition
private noncomputable abbrev d4:=@gurevichPressureAt
private abbrev d5:=@cascadeForbidden
private abbrev d6:=@renewalTrunc
private noncomputable abbrev d7:=@returnPartition
private abbrev d8:=@decodeCascadeWord
private abbrev d9:=@cascadePotential
private abbrev ea:=@IsTransitionPresentation
private noncomputable abbrev eb:=@returnGurevichPressure
private noncomputable abbrev ec:=@erealLogDiv
private noncomputable abbrev ed:=@growthRate
private abbrev ee:=@decodeCascadeSym
private abbrev ef:=@MatchesTransitionAt
private noncomputable abbrev eg:=@ksEntropy
private abbrev eh:=@renewalTransition
private abbrev ei:=@IsForbiddenPresentation
private noncomputable abbrev ej:=@variationalPressure
private abbrev ek:=@IsShiftInvariantProb
private noncomputable abbrev el:=@powerDecayPotential
private abbrev em:=@HasUniformVanishingVariation
private abbrev en:=@IsTopologicallyMixing
private abbrev eo:=@cascadeTrunc
private abbrev ep:=@cascadeMemory
private abbrev er:=@Set.univ
private noncomputable abbrev es:=@futurePartition
private abbrev et:=@IsHistoryFreeAfter
private abbrev eu:=@Ico
private abbrev ev:=@IsStronglyOneSummable
private abbrev ex:=@IsAdmissible
private abbrev ey:=@cascadeWindowValid
private abbrev ez:=@IsStronglyTransitionMixing
private abbrev eA:=@IsUniformlyOneSummable
private abbrev eB:=@IsLocallyHolder
private abbrev eC:=@List.get_eq_getElem
private abbrev eD:=@List.getD_eq_getElem?_getD
private abbrev eE:=@Real.exp_pos
private abbrev eF:=@List.getElem_append_left
private abbrev eG:=@List.getElem?_eq_getElem
private abbrev eH:=@List.getElem_append_right
private abbrev eI:=@mul_le_mul_of_nonneg_left
private abbrev eJ:=@mem_filter
private abbrev eK:=@List.length_append
private abbrev eL:=@List.length_replicate
private abbrev eM:=@ENNReal.ofReal_le_ofReal
private abbrev eN:=@mem_range
private abbrev eO:=@lt_of_lt_of_le
private abbrev eP:=@zero_add
private abbrev eQ:=@sum_le_sum_of_subset_of_nonneg
private abbrev eR:=@List.getElem_cons_zero
private abbrev eS:=@sum_congr
private abbrev eT:=@Option.getD_some
private abbrev eU:=@Nat.cast_nonneg
private abbrev eV:=@eventually_ge_atTop
private abbrev eW:=@List.length_cons
private abbrev eX:=@if_neg
private abbrev eY:=@IsProbabilityMeasure
private abbrev eZ:=@Finset.mem_biUnion
private abbrev e4:=@sum_le_sum
private abbrev e5:=CascadeSym
private abbrev e6:=@List.getElem_replicate
private abbrev e7:=List
private abbrev e8:=@List.length_singleton
private abbrev e9:=@div_le_div_of_nonneg_right
private abbrev fa:=@List.ext_getElem
private abbrev fb:=@List.length_nil
private abbrev fc:=@Eventually.of_forall
private abbrev fd:=@List.ne_nil_of_length_pos
private abbrev fe:=@ENNReal.tsum_comp_le_tsum_of_injective
private abbrev ff:=@mem_image
private abbrev fg:=@le_max_right
private abbrev fh:=@measureReal_nonneg
private abbrev fi:=@Int.emod_nonneg
private abbrev fj:=@Set.mem_ofPred_eq
private abbrev fk:=@ENNReal.toReal_ofReal
private abbrev fl:=@ENNReal.ofReal_mul
private abbrev fm:=@le_max_left
private abbrev fo:=@nsmul_eq_mul
private abbrev fp:=@if_pos
private abbrev fq:=@Finset.sum_fiberwise_of_maps_to
private abbrev fr:=@zero_lt_one
private abbrev ft:=@tendsto_const_nhds
private abbrev fw:=Finset
private abbrev fx:=@iSup_le
private abbrev fy:=@mul_nonneg
private abbrev fz:=@ENNReal.ofReal_ne_top
private abbrev fA:=@ENNReal.tsum_le_tsum
private abbrev fB:=@le_antisymm
private abbrev fC:=@mem_image_of_mem
private abbrev fD:=@congrArg
private abbrev fE:=@Nat.lt_succ_self
private abbrev fF:=@ENNReal.ofReal_sum_of_nonneg
private abbrev fG:=@Finset.le_sup
private noncomputable abbrev fH:=@Exists.choose
private abbrev fI:=@EReal.coe_le_coe_iff
private abbrev fJ:=@mul_le_mul_of_nonneg_right
private abbrev fK:=@sum_nonneg
private abbrev fM:=@sum_add_distrib
private abbrev fN:=@Real.exp_add
private abbrev fO:=@Nat.sub_self
private abbrev fP:=@Finset.mem_Ico
private abbrev fQ:=@Nat.cast_zero
private abbrev fR:=@ne_top_of_le_ne_top
private abbrev fS:=@Exists.choose_spec
private abbrev fT:=@Int.emod_eq_of_lt
private abbrev fU:=@summable_nat_add_iff
private abbrev fV:=@Int.emod_lt_of_pos
private abbrev fW:=EReal
private abbrev fX:=@List.getElem_cons_succ
private abbrev fY:=@Measure.map_apply
private abbrev fZ:=@Real.exp_nat_mul
private abbrev f0:=@List.cons_append
private abbrev f1:=@Finset.mem_sdiff
private abbrev f2:=@ENNReal.tsum_mul_left
private abbrev f3:=@Real.negMulLog_nonneg
private abbrev f4:=@List.getElem_mem
private abbrev f5:=@sum_const
private abbrev f6:=@Subtype.ext
private abbrev f7:=@le_rfl
private abbrev f8:=@Real.exp_le_exp
private abbrev f9:=@card_range
private abbrev ga:=@ENNReal.toReal_mono
private abbrev gb:=@Nat.add_one_ne_zero
private abbrev gc:=@Int.toNat_natCast
private abbrev gd:=@List.getElem_of_mem
private abbrev gf:=@atTop
private abbrev gg:=@ProbabilityMeasure.continuous_integral_boundedContinuousFunction
private abbrev gh:=@List.getElem_take
private abbrev gi:=@Integrable
private abbrev gj:=@Int.toNat_of_nonneg
private abbrev gk:=@List.length_take
private abbrev gl:=@measurable_pi_apply
private abbrev gm:=@Nat.mul_le_mul_right
private abbrev go:=@Set.indicator_of_notMem
private abbrev gp:=@Real.log_exp
private abbrev gq:=@add_zero
private abbrev gr:=@mem_union_left
private abbrev gs:=@List.getElem_ofFn
private abbrev gu:=@not_false_eq_true
private abbrev gv:=@mul_one
private abbrev gx:=@div_nonneg
private abbrev gy:=@measureReal_le_one
private abbrev gz:=@pow_succ
private abbrev gA:=@Real.negMulLog_zero
private abbrev gB:=@Nat.cast_pos
private abbrev gC:=@Filter.le_limsup_of_frequently_le
private abbrev gD:=@ENNReal.ofReal_tsum_of_nonneg
private abbrev gE:=@lt_of_le_of_lt
private abbrev gF:=@sum_range_succ
private abbrev gG:=@Measure.finsetSum_apply
private abbrev gH:=@tendsto_order
private abbrev gI:=@MeasurableSet
private abbrev gJ:=@Function.Injective
private abbrev gK:=@Nat.add_sub_cancel
private abbrev gL:=@measureReal_def
private abbrev gM:=MeasurableSpace
private abbrev gN:=@div_le_div_of_nonneg_left
private abbrev gO:=@Real.exp_lt_one_iff
private abbrev gP:=@mul_sum
private abbrev gQ:=@div_le_iff₀
private abbrev gR:=@MeasurableSingletonClass
private abbrev gS:=@Set.mem_preimage
private abbrev gT:=@le_iSup₂_of_le
private abbrev gU:=@add_le_add_right
private abbrev gV:=@le_of_forall_pos_le_add
private abbrev gW:=@div_pos
private abbrev gX:=@List.getElem?_append_left
private abbrev gY:=@mul_assoc
private abbrev gZ:=@mem_union_right
private abbrev g0:=@integrable_const
private abbrev g3:=TopologicalSpace
private abbrev g4:=@List.getElem_drop
private abbrev g5:=@Nat.pow_le_pow_right
private abbrev g6:=@one_mul
private abbrev g7:=@Measure
private abbrev g8:=@List.prod_nil
private abbrev g9:=@le_div_iff₀
private abbrev hG:=@pow_le_pow_left₀
private abbrev hJ:=@sum_range_add
private abbrev hO:=@Finset.nonempty_of_ne_empty
private abbrev hW:=@pow_succ'
private abbrev hX:=@Function.iterate_zero
private abbrev hY:=@ENNReal.ofReal_toReal
private abbrev ia:=@List.append_inj_left'
private abbrev ib:=@List.map_nil
private abbrev ic:=ENNReal
private abbrev ie:=@Real.log_le_log
private abbrev ig:=@List.map_append
private abbrev ii:=@Nat.strong_induction_on
private abbrev ij:=@Set.disjoint_left
private noncomputable abbrev ik:=@BoundedContinuousFunction.mkOfBound
private abbrev il:=@le_iSup_of_le
private abbrev im:=@ENNReal.toReal_pos
private abbrev io:=@ENNReal.ofReal_pos
private abbrev ip:=@List.getElem_singleton
private abbrev iq:=@pow_nonneg
private abbrev ir:=@lt_of_le_of_ne
private abbrev iu:=@sum_sub_distrib
private abbrev iv:=@List.map_cons
private abbrev iw:=@List.prod_append
private abbrev ix:=@List.eq_of_mem_replicate
private abbrev iy:=@disjoint_left
private abbrev iz:=@Real.exp_log
private abbrev iA:=@EReal.coe_lt_coe_iff
private abbrev iB:=@Real.log_le_sub_one_of_pos
private abbrev iC:=@Set.PairwiseDisjoint
private abbrev iD:=@Set.indicator_of_mem
private abbrev iE:=@Measure.smul_apply
private abbrev iF:=@le_trans
private abbrev iG:=@continuousOn_const
private abbrev iH:=@ProbabilityMeasure
private abbrev iI:=@Real.exp_zero
private abbrev iJ:=@EReal.coe_lt_top
private abbrev iK:=@ENNReal.toReal_natCast
private abbrev iL:=@mul_pos
private abbrev iM:=@Set.mem_singleton_iff
private abbrev iN:=@Set.mem_iUnion
private abbrev iO:=@List.prod_cons
private abbrev iP:=@Summable.of_nonneg_of_le
private abbrev iQ:=@measure_ne_top
private abbrev iR:=@Nat.cast_one
private abbrev iS:=@Nat.succ_pos
private abbrev iT:=@Int.sub_emod
private abbrev iU:=@ENNReal.ofReal_lt_ofReal_iff
private abbrev iV:=CascadeSym.zero
private abbrev iW:=@sum_mul
private abbrev iX:=@summable_geometric_of_lt_one
private abbrev iY:=@tendsto_atTop_iSup
private abbrev iZ:=@Nat.cast_ne_zero
private abbrev i0:=@continuous_apply
private abbrev i1:=@pow_pos
private abbrev i2:=@continuous_iff_continuousAt
private abbrev i3:=@mul_div_assoc
private abbrev i4:=@Function.iterate_succ'
private abbrev i5:=@Function.iterate_add_apply
private abbrev i6:=@List.append_assoc
private abbrev i7:=@Nat.lt_succ_of_le
private abbrev i8:=@div_lt_div_of_pos_left
private abbrev i9:=@measureReal_biUnion_finset
private abbrev ja:=@sum_image
private abbrev jb:=@smul_eq_mul
private abbrev jc:=@sum_biUnion
private abbrev jd:=@le_of_forall_lt_imp_le_of_dense
private abbrev je:=@lt_trans
private abbrev jf:=@mul_le_of_le_one_left
private abbrev jg:=@Nat.pos_of_ne_zero
private abbrev jh:=@DiscreteTopology
private abbrev ji:=@Real.log_mul
private abbrev jj:=@Real.log_div
private abbrev jk:=@exists_nat_ge
private abbrev jl:=@sum_singleton
private abbrev jm:=@Set.mem_iInter
private abbrev jn:=@List.eq_nil_of_length_eq_zero
private abbrev jo:=@Finset.mem_Icc
private abbrev jp:=@Measure.dirac_apply'
private abbrev jq:=@sub_self
private abbrev jr:=@Filter.frequently_atTop
private abbrev js:=@Filter.eventually_atTop
private abbrev jt:=@Nat.add_sub_cancel_left
private abbrev ju:=@Function.comp_def
private abbrev jv:=@List.append_cancel_left
private abbrev jw:=@measure_mono_null
private abbrev jx:=@ENNReal.le_tsum
private abbrev jy:=@List.dropLast_append_getLast
private abbrev jz:=@List.range_succ
private abbrev jA:=Nat.pair
private abbrev jB:=@Nat.mul_le_mul_left
private abbrev jC:=@congrFun
private abbrev jD:=@le_of_eq
private abbrev jE:=@Int.mul_add_emod_self_right
private abbrev jF:=@List.ext_get
private abbrev jG:=@div_le_div_iff_of_pos_right
private abbrev jH:=@tsum_nonneg
private abbrev jI:=@one_ne_zero
private abbrev jJ:=@single_le_sum
private abbrev jK:=@filter_subset
private abbrev jL:=@List.length_drop
private abbrev jM:=@List.cons_ne_nil
private abbrev jN:=@EReal.bot_lt_coe
private abbrev jO:=@List.append_ne_nil_of_right_ne_nil
private abbrev jP:=@List.getElem?_append_right
private abbrev jQ:=@MeasurableSet.univ
private abbrev jR:=@Nat.add_mul_mod_self_right
private abbrev jS:=@tendsto_atTop_iInf
private abbrev jT:=@div_mul_eq_mul_div
private abbrev jU:=@Int.mul_ediv_add_emod
private abbrev jV:=@Filter.frequently_lt_of_lt_limsup
private abbrev jW:=BoundedContinuousFunction
private abbrev jX:=@Measure.map_map
private abbrev jY:=@Nat.zero_lt_one
private abbrev jZ:=@mem_union
private abbrev j0:=@List.get_mem
private abbrev j1:=@List.take_succ_eq_append_getElem
private abbrev j2:=@Nat.succ_le_of_lt
private abbrev j3:=@mem_biUnion
private abbrev j4:=@EReal.coe_ennreal_toReal
private abbrev j5:=@List.mem_cons
private abbrev j6:=@List.singleton_injective
private abbrev j7:=@mem_singleton
private abbrev j8:=@tsum_geometric_of_lt_one
private abbrev j9:=@ENNReal.toReal_zero
private abbrev ka:=@ENNReal.ofReal_zero
private abbrev kb:=@List.map_congr_left
private abbrev kc:=@List.getElem?_cons_zero
private abbrev kd:=@Int.natCast_dvd_natCast
private abbrev ke:=@bot_le
private abbrev kf:=@pow_zero
private abbrev kg:=@mul_comm
private abbrev kh:=@mul_div_cancel_right₀
private abbrev ki:=@sum_eq_zero
private abbrev kj:=@ENNReal.tsum_prod'
private abbrev kk:=@ENNReal.tsum_toReal_eq
private abbrev kl:=@Nat.add_comm
private abbrev km:=@Real.lt_log_iff_exp_lt
private abbrev kn:=@List.mem_map
private abbrev ko:=@Real.exp_sum
private abbrev kp:=@Real.dist_eq
private abbrev kq:=@Fin.forall_fin_one
private abbrev kr:=@Nat.lt_of_lt_of_le
private abbrev ks:=@Nat.dvd_of_mod_eq_zero
private abbrev kt:=@min_eq_right
private abbrev ku:=@one_div_mul_eq_div
private abbrev kv:=@mul_le_of_le_one_right
private abbrev kw:=@Set.mem_biUnion
private abbrev kx:=@mul_zero
private abbrev ky:=@prod_range_succ
private abbrev kz:=@sum_neg_distrib
private abbrev kA:=@sum_empty
private abbrev kB:=@ENNReal.hasSum_toReal
private abbrev kC:=@Finset.sum_range_succ
private abbrev kD:=@Set.mem_compl_iff
private abbrev kE:=@Set.preimage_univ
private abbrev kF:=@List.mem_toFinset
private abbrev kG:=@MeasurableSet.iInter
private abbrev kH:=@Nat.cast_ofNat
private abbrev kI:=CascadeSym.one
private abbrev kJ:=@range_zero
private abbrev kK:=@add_le_add
private abbrev kL:=@Nat.mod_eq_of_lt
private abbrev kM:=@List.getElem_map
private abbrev kN:=@iSup_mono
private abbrev kO:=@continuous_const
private abbrev kP:=@List.replicate_eq_nil_iff
private abbrev kQ:=@Real.sum_le_exp_of_nonneg
private abbrev kR:=@continuous_coe_real_ereal
private abbrev kS:=@ENNReal.sum_le_tsum
private abbrev kT:=@List.prod_replicate
private abbrev kU:=@Set.indicator_apply
private abbrev kV:=@Int.zero_emod
private abbrev kW:=@Int.dvd_iff_emod_eq_zero
private abbrev kX:=@pow_le_one₀
private abbrev kY:=@List.head?_cons
private abbrev kZ:=@Real.exp_lt_exp
private abbrev k1:=@isOpen_discrete
private abbrev k2:=@add_div
private abbrev k3:=@sum_union_inter
private abbrev k4:=@le_iSup
private abbrev k5:=@sum_pos
private abbrev k6:=@sum_range_succ'
private abbrev k7:=@ENNReal.ofReal_one
private abbrev k8:=@ENNReal.ofReal_pow
private abbrev k9:=@ENNReal.toReal_one
private abbrev la:=@ENNReal.div_ne_top
private abbrev lb:=@ENNReal.toReal_div
private abbrev lc:=@Int.add_emod_right
private abbrev ld:=@List.map_replicate
private abbrev lf:=@List.mem_singleton
private abbrev lg:=@Filter.limsup_le_limsup
private abbrev lh:=@ENNReal.summable_toReal
private abbrev li:=@add_assoc
private abbrev lj:=@min_eq_left
private abbrev lk:=@min_le_left
private abbrev ll:=@zero_le_one
private abbrev lm:=@tsum_eq_sum
private abbrev ln:=@zero_le_two
private abbrev lo:=@ENNReal.tsum_mul_right
private abbrev lp:=@Finset.sum_add_distrib
private abbrev lq:=@Nat.mul_mod_right
private abbrev lr:=@List.take_of_length_le
private abbrev ls:=@List.map_map
private abbrev lu:=@Nat.succ_mul
private abbrev lv:=@Real.rpow_natCast
private abbrev lw:=@mul_div_cancel_left₀
private abbrev lx:=@measure_iUnion
private abbrev ly:=@zero_mul
private abbrev lz:=@sum_div
private abbrev lA:=@min_le_right
private abbrev lB:=@lt_of_not_ge
private abbrev lC:=@mem_insert_of_mem
private abbrev lD:=@ENNReal.toReal_nonneg
private abbrev lE:=@Real.continuousAt_log
private abbrev lF:=@ENNReal.ofReal_lt_top
private abbrev lG:=@List.countP_replicate
private abbrev lH:=@union_sdiff_of_subset
private abbrev lI:=@List.prod_nonneg
private abbrev lJ:=@Finset.sum_image
private abbrev lK:=@Real.norm_eq_abs
private abbrev lL:=@Nat.ble_eq
private abbrev lM:=@abs_nonneg
private abbrev lN:=@sum_union
private abbrev lO:=@sum_filter
private abbrev lP:=Set
private abbrev lQ:=@Int.emod_emod
private abbrev lR:=@Nat.zero_le
private abbrev lS:=@Finset.disjoint_left
private abbrev lT:=@ENNReal.iSup_eq_zero
private abbrev lU:=@Finset.single_le_sum
private abbrev lV:=@pow_le_pow_of_le_one
private abbrev lW:=@mem_product
private abbrev lX:=@sum_comm
private abbrev lY:=@AEStronglyMeasurable
private abbrev lZ:=@Nat.le_add_left
private abbrev l0:=@Nat.unpair_pair
private abbrev l1:=@Nat.div_add_mod
private abbrev l2:=@List.mem_append
private abbrev l3:=@Nat.lt_pow_self
private abbrev l4:=@abs_le
private abbrev l5:=@List.length_pos_iff
private abbrev l6:=@List.getLast_concat
private abbrev l7:=@Real.exp_le_one_iff
private abbrev l8:=@add_sub_cancel_left
private abbrev l9:=@div_le_one_of_le₀
private abbrev ma:=@dvd_mul_of_dvd_left
private abbrev mb:=@Nat.card_Ico
private abbrev mc:=@Real.exp_neg
private abbrev md:=@pow_one
private abbrev me:=@dif_pos
private abbrev mf:=@ENNReal.one_ne_top
private abbrev mg:=@List.foldl_nil
private abbrev mh:=@List.map_singleton
private abbrev mi:=@List.mem_range
private abbrev mj:=@List.mem_cons_self
private abbrev ml:=@List.getElem_range
private abbrev mm:=@sub_add_cancel
private abbrev mn:=@sub_zero
private abbrev mo:=@zero_sub
private abbrev mq:=@sum_attach
private abbrev mr:=@sum_insert
private abbrev ms:=@add_nonneg
private abbrev mt:=@tsum_congr
private abbrev mu:=@div_right_comm
private abbrev mv:=@Monotone
private abbrev mw:=@Nat.cast_le
private abbrev mx:=@mul_le_mul'
private abbrev my:=@EReal.coe_add
private abbrev mz:=@Nat.find_spec
private abbrev mA:=@div_self
private abbrev mB:=@range_one
private abbrev mC:=@Nat.mod_lt
private abbrev mD:=@mul_sub
private abbrev mE:=@add_mul
private abbrev mF:=@prod_congr
private abbrev mG:=@mul_le_mul
private lemma aa {a : Type*} (k : ℕ) (x : ℤ → a) (i : ℤ) : (dP^[k] x) i = x (i + (k : ℤ)) := by
 induction k generalizing x with
 | zero=>simp only[hX,id_eq,fQ,gq]
 | succ k ih=>rw[Function.iterate_succ_apply,ih];simp only[shift,Nat.cast_add,iR];congr 1;omega
private lemma ab {a : Type*} [g3 a] : Continuous (dP : (ℤ → a) → ℤ → a) :=
  continuous_pi fun i => i0 (i + 1)
private lemma ac {α : Type*} [gM α] : Measurable (dP : (ℤ → α) → ℤ → α) :=
  measurable_pi_iff.mpr fun i => gl (i + 1)
private def ad {a : Type*} (x : ℤ → a) : ℤ → a := fun i => x (i - 1)
private lemma ae {a : Type*} (x : ℤ → a) : dP (ad x) = x := by
 funext i;simp only[shift,ad];congr 1;omega
private lemma af {a : Type*} (x : ℤ → a) : ad (dP x) = x := by
 funext i;simp only[shift,ad];congr 1;omega
private lemma ag {b : Type*} {X : lP (ℤ → b)} (a : ∀ x, x ∈ X ↔ dP x ∈ X) (k : ℕ) (x : ℤ → b) :
 x ∈ X ↔ dP^[k] x ∈ X := by
 induction k generalizing x with
 | zero=>simp only[hX,id_eq]
 | succ k ih=>exact(a x).trans (ih (dP x))
private def ah {a : Type*} (m : ℤ) (x : ℤ → a) : ℤ → a := fun i => x (i + m)
private lemma ai {c : Type*} {X : lP (ℤ → c)} (a : ∀ x, x ∈ X ↔ dP x ∈ X) (m : ℤ) (x : ℤ → c) :
 x ∈ X ↔ ah m x ∈ X := by
 induction m using Int.induction_on with
 | zero=>
  have d:ah 0 x=x:=funext fun i=>by simp only[ah,gq]
  rw[d]
 | succ k ih=>
  have b:ah ((k:ℤ)+1) x=dP (ah (k:ℤ) x):= funext fun i=>by simp only[ah,shift];congr 1;omega
  rw[b];exact ih.trans (a _)
 | pred k ih=>
  have b:dP (ah (-(k:ℤ)-1) x)=ah (-(k:ℤ)) x:= funext fun i=>by simp only[ah,shift];congr 1;omega
  exact ih.trans (by rw[←b];exact(a _).symm)
private lemma aj {a : Type*} (w : e7 a) (x : ℤ → a) (j : ℤ) : dX w (dP x) j ↔ dX w x (j + 1) := by
 simp only[OccursAt,shift];refine⟨fun h i=>?_,fun h i=>?_⟩<;>simpa only[add_right_comm,li] using h i
private lemma ak {b : Type*} (w : e7 b) (x : ℤ → b) : Occurs w (dP x) ↔ Occurs w x := by
 refine⟨fun⟨j,a⟩=>⟨j+1,(aj w x j).mp a⟩,fun⟨j,a⟩=>⟨j-1,(aj w x (j-1)).mpr ?_⟩⟩
 simpa only[mm] using a
private lemma al {b : Type*} (w : e7 b) (x : ℤ → b) (j m : ℤ) :
 dX w (ah m x) j ↔ dX w x (j + m) := by
 simp only[OccursAt,ah];refine⟨fun h i=>?_,fun h i=>?_⟩
 · have a:=h i;rwa[show j+(i.1:ℤ)+m=j+m+(i.1:ℤ) by omega] at a
 · have a:=h i;rwa[show j+m+(i.1:ℤ)=j+(i.1:ℤ)+m by omega] at a
private lemma am {a : Type*} [g3 a] [jh a] (w : e7 a) (j : ℤ) : IsOpen {x : ℤ → a | dX w x j} := by
 have b:{x:ℤ→a|dX w x j}=⋂ i:Fin w.length,(fun x:ℤ→a=>x (j+(i.1:ℤ)))⁻¹'{w.get i}:=by
  ext x;simp only[fj,OccursAt,jm,gS,iM]
 rw[b];exact isOpen_iInter_of_finite fun i=>(k1 _).preimage (i0 _)
private lemma ao {a : Type*} [g3 a] [jh a]
 (w : e7 a) (j : ℤ) : IsClosed {x : ℤ → a | dX w x j} := by
 have b:{x:ℤ→a|dX w x j}=⋂ i:Fin w.length,(fun x:ℤ→a=>x (j+(i.1:ℤ)))⁻¹'{w.get i}:=by
  ext x;simp only[fj,OccursAt,jm,gS,iM]
 rw[b];exact isClosed_iInter fun i=>(isClosed_discrete _).preimage (i0 _)
private lemma ap {a : Type*} [gM a] [gR a] (w : e7 a) (j : ℤ) : gI {x : ℤ → a | dX w x j} := by
 have b:{x:ℤ→a|dX w x j}=⋂ i:Fin w.length,(fun x:ℤ→a=>x (j+(i.1:ℤ)))⁻¹'{w.get i}:=by
  ext x;simp only[fj,OccursAt,jm,gS,iM]
 rw[b];exact kG fun i=>(measurableSet_singleton _).preimage (gl _)
private lemma ar {α : Type*} [gM α] [gR α] (w : e7 α) : gI (dG w) := ap w 0
private def au {a : Type*} (x : ℤ → a) (j : ℤ) (L : ℕ) : e7 a :=
  List.ofFn fun i : Fin L => x (j + (i.1 : ℤ))
private lemma av {a : Type*} (x : ℤ → a) (j : ℤ) (L : ℕ) : (au x j L).length = L := List.length_ofFn
private lemma aw {a : Type*} (x : ℤ → a) (j : ℤ) (L : ℕ) : dX (au x j L) x j := by
 intro i;rw[eC];simp only[au,gs]
private lemma ax {b : Type*} {w : e7 b} {x : ℤ → b} {j : ℤ} (h : dX w x j) : w = au x j w.length :=
  fa (by simp only [av]) fun k a d => by
    have c := h ⟨k, a⟩
    simp only [au, gs, eC] at c ⊢
    exact c.symm
private lemma ay {α : Type*} (L : ℕ) :
 Pairwise fun u v : {w : e7 α // w.length = L} => Disjoint (dG u.1) (dG v.1) := by
 intro u v a;rw[ij];intro x c b;apply a;apply f6
 rw[ax c,ax b,u.2,v.2]
private lemma az {a : Type*} [g3 a] [jh a] (F : ℕ → e7 a) (n : ℕ) : IsClosed (dM F n) := by
 have b:dM F n=⋂ (i:ℕ) (_:i<n) (j:ℤ),{x|dX (F i) x j}ᶜ:=by
  ext x;simp only[upperShift,Occurs,fj,jm,kD,not_exists]
 rw[b]
 exact isClosed_iInter fun i=>isClosed_iInter fun _=>isClosed_iInter fun j=>
  (am (F i) j).isClosed_compl
private lemma aA {a : Type*} [g3 a] [jh a] (T : ℕ → e7 a × a) (n : ℕ) : IsCompact (dQ T n) := by
 classical
 let A:fw a:=(dI n).image fun i=>(T i).2;have b:dQ T n⊆er.pi fun _:ℤ=>(A:lP a):=by
  intro x f j _;rcases f j with⟨i,c, -, -,d⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr c,d.symm⟩)
 have g:IsCompact (er.pi fun _:ℤ=>(A:lP a)):= isCompact_univ_pi fun _=>A.finite_toSet.isCompact
 have e:IsClosed (dQ T n):=by
  have f:dQ T n=⋂ j:ℤ,⋃ i:Fin n,{x:ℤ→a|ef (T i.1) x j}:=by
   ext x;simp only[lowerShift,fj,jm,iN]
   exact forall_congr' fun _=> ⟨fun⟨i,d,c⟩=>⟨⟨i,d⟩,c⟩,fun⟨i,c⟩=>⟨i.1,i.2,c⟩⟩
  rw[f];refine isClosed_iInter fun j=>isClosed_iUnion_of_finite fun i=>?_
  by_cases c:(T i.1).1=[]
  · have d:{x:ℤ→a|ef (T i.1) x j}=∅:=by
     ext x;simp only[fj,MatchesTransitionAt,c,ne_eq,not_true_eq_false,
      false_and,Set.mem_empty_iff_false]
    rw[d];exact isClosed_empty
  · have d:{x:ℤ→a|ef (T i.1) x j}=
      {x|dX (T i.1).1 x (j-((T i.1).1.length:ℤ))}∩ ((fun x:ℤ→a=>x j)⁻¹'{(T i.1).2}):=by
     ext x;simp only[fj,MatchesTransitionAt,c,ne_eq,gu,true_and,Set.mem_inter_iff,gS,iM]
    rw[d];exact(ao _ _).inter ((isClosed_discrete _).preimage (i0 j))
 exact g.of_isClosed_subset e b
/-- Structural properties of forbidden-word and transition presentations: `upperShift F` is an
antitone sequence of closed shift-invariant sets intersecting in `X`, and `lowerShift T` is a
monotone sequence of compact shift-invariant subsets of `X`. -/
theorem subshift_of_presentations {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {X : Set (ℤ → α)} {F : ℕ → List α} {T : ℕ → List α × α} {N : α → ℕ}
    (hF : IsForbiddenPresentation X F) (hT : IsTransitionPresentation X T N) :
    IsClosed X ∧ (∀ x : ℤ → α, x ∈ X ↔ shift x ∈ X) ∧
      Antitone (upperShift F) ∧ (⋂ n : ℕ, upperShift F n) = X ∧
      (∀ n : ℕ, IsClosed (upperShift F n) ∧
        ∀ x : ℤ → α, x ∈ upperShift F n ↔ shift x ∈ upperShift F n) ∧
      Monotone (lowerShift T) ∧ (⋃ n : ℕ, lowerShift T n) ⊆ X ∧
      (∀ n : ℕ, IsCompact (lowerShift T n) ∧
        ∀ x : ℤ → α, x ∈ lowerShift T n ↔ shift x ∈ lowerShift T n) := by
 have q:Antitone (dM F):=fun m n l x d i p=>d i (eO p l);have b:(⋂ n:ℕ,dM F n)=X:=by
  ext x;simp only[jm,upperShift,fj,hF.2];exact⟨fun h i=>h (i+1) i (fE i),fun h _ i _=>h i⟩
 have v:IsClosed X:=b▸isClosed_iInter (az F)
 have e:∀ n x,x∈dM F n↔dP x∈dM F n:=fun n x=>by
  simp only[upperShift,fj,ak]
 have t:∀ x,x∈X↔dP x∈X:=fun x=>by
  simp only[hF.2,ak]
 have k:mv (dQ T):=fun m n l x d j=>
  let ⟨i,p,g⟩:=d j;⟨i,eO p l,g⟩
 have c:(⋃ n:ℕ,dQ T n)⊆X:=by rintro x ⟨_,⟨n,rfl⟩,d⟩;exact(hT.2 x).mpr fun j=>let ⟨i,_,g⟩:=d j;⟨i,g⟩
 have f:∀ n x,x∈dQ T n↔dP x∈dQ T n:=fun n x=>by
  refine⟨fun d j=>?_,fun d j=>?_⟩
  · rcases d (j+1) with⟨i,p,s,u,o⟩;refine⟨i,p,s,(aj _ _ _).mpr ?_,o⟩
    rwa[show j-((T i).1.length:ℤ)+1=j+1-((T i).1.length:ℤ) by omega]
  · rcases d (j-1) with⟨i,p,s,u,o⟩;have g:=(aj _ _ _).mp u
    rw[show j-1-((T i).1.length:ℤ)+1=j-((T i).1.length:ℤ) by omega] at g;refine⟨i,p,s,g,?_⟩
    simpa only[shift,mm] using o
 exact⟨v,t,q,b,fun n=>⟨az F n,e n⟩,k,c,fun n=>⟨aA T n,f n⟩⟩
private abbrev mH:=@subshift_of_presentations
private lemma aB {a b : ic} (h : a ≤ b) (L : ℕ) : ec a L ≤ ec b L := by
 by_cases d:a=0
 · simp only[erealLogDiv,d,↓reduceIte,ke]
 by_cases f:b=⊤
 · simp only[erealLogDiv,f,ENNReal.top_ne_zero,↓reduceIte,le_top]
 have c:a≠⊤:=fR f h;have g:b≠0:=fun e=>d (le_bot_iff.mp (by rwa[e] at h))
 simp only[erealLogDiv,d,c,g,f,↓reduceIte,fI];exact e9 (ie (im d c) (ga f h)) (eU L)
private lemma aC {a b : ℕ → ic} (h : ∀ᶠ L in gf, a L ≤ b L) : ed a ≤ ed b :=
  lg (h.mono fun L c => aB c L)
private lemma aD {Z : ℕ → ic} {C p : ℝ} (g : 0 < C)
 (h : ∀ᶠ L in gf, Z L ≤ ofReal (C * exp ((L : ℝ) * p))) : ed Z ≤ (p : fW) := by
 have j:Tendsto (fun L:ℕ=>log C/(L:ℝ)+p) gf (nhds p):=by
  simpa only[eP] using ((ft (x:=log C)).div_atTop tendsto_natCast_atTop_atTop).add ft
 have b:Tendsto (fun L:ℕ=>((log C/(L:ℝ)+p:ℝ):fW)) gf (nhds (p:fW)):=kR.continuousAt.tendsto.comp j
 rw[←b.limsup_eq];have e:∀ᶠ L:ℕ in gf,_:=h.and (eventually_gt_atTop (0:ℕ))
 refine lg (e.mono fun L ⟨k,f⟩=>?_)
 have a:0<C*exp ((L:ℝ)*p):=iL g (eE _);refine(aB k L).trans ?_
 have d:ofReal (C*exp ((L:ℝ)*p))≠0:=(io.mpr a).ne';have c:ofReal (C*exp ((L:ℝ)*p))≠⊤:=fz
 simp only[erealLogDiv,d,c,↓reduceIte,fk a.le,fI]
 rw[ji g.ne' (Real.exp_ne_zero _),gp,k2,lw p (iZ.mpr f.ne')]
private lemma aE {Z : ℕ → ic} {C p : ℝ} (a : 0 < C) {L₀ : ℕ}
 (h : ∀ L ≥ L₀, Z L ≤ ofReal (C * exp ((L : ℝ) * p))) : ed Z ≤ (p : fW) := aD a ((eV L₀).mono h)
private lemma aF {Z : ℕ → ic} {k : ℕ → ℕ} {C p : ℝ} (e : Tendsto k gf gf) (t : 0 < C)
 (h : ∀ n : ℕ, ofReal (C * exp ((k n : ℝ) * p)) ≤ Z (k n)) : (p : fW) ≤ ed Z := by
 refine jd fun(q:fW) u=>?_
 cases q using EReal.rec with
 | bot=>exact ke
 | top=>exact(not_top_lt u).elim
 | coe s=>
  have m:s<p:=iA.mp u;have l:Tendsto (fun n:ℕ=>(k n:ℝ)) gf gf:= tendsto_natCast_atTop_atTop.comp e
  have o:Tendsto (fun n:ℕ=>log C/(k n:ℝ)+p) gf (nhds p):=by
   simpa only[eP] using ((ft (x:=log C)).div_atTop l).add ft
  have d:∀ᶠ n in gf,s<log C/(k n:ℝ)+p∧0<k n:=
   (o.eventually (lt_mem_nhds m)).and (e.eventually (eventually_gt_atTop (0:ℕ)))
  refine gC ?_ (isBoundedUnder_of ⟨⊤,fun _=>le_top⟩)
  rw[jr];intro N
  rcases((d.and (e.eventually (eV N)))).exists with
   ⟨n,⟨g,j⟩,f⟩
  refine⟨k n,f,iF ?_ (aB (h n) (k n))⟩
  have a:0<C*exp ((k n:ℝ)*p):=iL t (eE _)
  have c:ofReal (C*exp ((k n:ℝ)*p))≠0:=(io.mpr a).ne';have b:ofReal (C*exp ((k n:ℝ)*p))≠⊤:=fz
  simp only[erealLogDiv,c,b,↓reduceIte,fk a.le,fI]
  rw[ji t.ne' (Real.exp_ne_zero _),gp,k2,lw p (iZ.mpr j.ne')];exact g.le
private lemma aG {Z : ℕ → ic} {C p : ℝ} (a : 0 < C) {L₀ : ℕ}
 (h : ∀ L ≥ L₀, ofReal (C * exp ((L : ℝ) * p)) ≤ Z L) : (p : fW) ≤ ed Z :=
  aF (k := fun n => n + L₀)
    (tendsto_add_atTop_nat L₀) a
    (fun n => h (n + L₀) (lZ L₀ n))
private lemma aH {Z : ℕ → ic} (h : ∃ᶠ L in gf, Z L = ⊤) : ed Z = ⊤ :=
  top_unique <| gC (h.mono fun L a => by
    simp only [erealLogDiv, a, ENNReal.top_ne_zero, ↓reduceIte, f7])
private lemma aI {c : Type*} {a b : lP (ℤ → c)} (h : a ⊆ b)
 (d : (ℤ → c) → ℝ) (L : ℕ) : dY a d L ≤ dY b d L :=
  fA fun _ => kN fun _ => iSup_mono' fun e => ⟨h e, f7⟩
private lemma aJ {d : Type*} {a b : lP (ℤ → d)} (h : a ⊆ b) (c : (ℤ → d) → ℝ) : dT a c ≤ dT b c :=
  aC (fc fun L => aI h c L)
private lemma aK {d : Type*} {b c : lP (ℤ → d)} (h : b ⊆ c) (f : (ℤ → d) → ℝ) (a : d) (L : ℕ) :
 dR b f a L ≤ dR c f a L := by
 let j:{x:ℤ→d//x∈b∧dP^[L] x=x∧x 0=a}→
   {x:ℤ→d//x∈c∧dP^[L] x=x∧x 0=a}:=
  fun x=>⟨x.1,h x.2.1,x.2.2⟩
 have e:gJ j:=fun _ _ g=> f6 (fD (fun z=>z.1) g);exact fe e (fun x=>ofReal (exp (dH f L x.1)))
private lemma aL {d : Type*} {b c : lP (ℤ → d)} (h : b ⊆ c)
 (e : (ℤ → d) → ℝ) (a : d) : d4 b e a ≤ d4 c e a := aC (fc fun L => aK h e a L)
private lemma aM {e : Type*} {b c : lP (ℤ → e)} (h : b ⊆ c) (d : (ℤ → e) → ℝ) : dN b d ≤ dN c d :=
  kN fun a => aL h d a
private lemma aN {h : Type*} {x y : ℤ → h} {L : ℕ} (t : 0 < L)
 (s : dP^[L] x = x) (o : dP^[L] y = y) (p : au x 0 L = au y 0 L) : x = y := by
 have a:∀ z:ℤ→h,dP^[L] z=z→∀ m:ℤ,z (m+(L:ℤ))=z m:=by
  intro z g m
  have:=jC g m
  rwa[aa] at this
 have c:∀ z:ℤ→h,dP^[L] z=z→∀ i:ℤ,z i=z (i % (L:ℤ)):=by
  intro z g i;have d:∀ q:ℤ,z (i % (L:ℤ)+(L:ℤ)*q)=z (i % (L:ℤ)):=by
   intro q;induction q using Int.induction_on with
   | zero=>simp only[kx,gq]
   | succ k ih=>rw[show i % (L:ℤ)+(L:ℤ)*((k:ℤ)+1)= (i % (L:ℤ)+(L:ℤ)*(k:ℤ))+(L:ℤ) by ring,a z g,ih]
   | pred k ih=>
    rw[←a z g (i % (L:ℤ)+(L:ℤ)*(-(k:ℤ)-1)),show i % (L:ℤ)+(L:ℤ)*(-(k:ℤ)-1)+(L:ℤ)=
      i % (L:ℤ)+(L:ℤ)*(-(k:ℤ)) by ring,ih]
  have f:=d (i/(L:ℤ));rwa[Int.emod_add_mul_ediv] at f
 funext i
 rw[c x s i,c y o i];have e:(0:ℤ)<(L:ℤ):=gB.mpr t;have n:0 ≤ i % (L:ℤ):=fi i e.ne'
 have j:(i % (L:ℤ)).toNat<L:=by have:=fV i e;omega
 have b:=fD (fun l:e7 h=>l.getD (i % (L:ℤ)).toNat (x 0)) p
 simp only[au,eD,List.getElem?_ofFn,j,↓reduceDIte,eP,eT,gj n] at b;exact b
private lemma aO {b : Type*} (Y : lP (ℤ → b)) (d : (ℤ → b) → ℝ) (a : b) {L : ℕ} (j : 0 < L) :
 dR Y d a L ≤ d7 Y d a L := by
 let f:{x:ℤ→b//x∈Y∧dP^[L] x=x∧x 0=a}→{w:e7 b//w.length=L}:= fun x=>⟨au x.1 0 L,av x.1 0 L⟩
 have c:gJ f:=fun x y h=> f6 (aN j x.2.2.1 y.2.2.1 (fD Subtype.val h))
 let g:{w:e7 b//w.length=L}→ic:=fun w=>
  ⨆ (x:ℤ→b) (_:x∈Y) (_:dX w.1 x 0) (_:x 0=a) (_:x (L:ℤ)=a),ofReal (exp (dH d L x))
 calc
   dR Y d a L
   ≤ ∑' x:{x:ℤ→b//x∈Y∧dP^[L] x=x∧x 0=a},g (f x):=by
    refine fA fun x=>?_
    have e:x.1 (L:ℤ)=a:=by
     have:=jC x.2.2.1 0
     rw[aa,eP] at this;exact this.trans x.2.2.2
    exact gT x.1 x.2.1 <| gT (aw x.1 0 L) x.2.2.2<|il e f7
  _ ≤ ∑' w:{w:e7 b//w.length=L},g w:=
    fe c g
private lemma aP {c : Type*} (Y : lP (ℤ → c)) (b : (ℤ → c) → ℝ) (a : c) (L : ℕ) :
 d7 Y b a L ≤ dY Y b L := by
 refine fA fun w=>?_
 refine fx fun x=>fx fun f=>fx fun d=>fx fun _=>fx fun _=>?_
 have e:ofReal (exp (dH b w.1.length x))≤dU Y b w.1:= gT x f (il d f7);rwa[w.2] at e
private lemma aQ {c : Type*} (Y : lP (ℤ → c)) (b : (ℤ → c) → ℝ) : dN Y b ≤ eb Y b :=
  kN fun a => aC
    ((eventually_gt_atTop (0 : ℕ)).mono fun _ d => aO Y b a d)
private lemma aR {c : Type*} (Y : lP (ℤ → c)) (b : (ℤ → c) → ℝ) : eb Y b ≤ dT Y b :=
  fx fun a => aC
    (fc fun L => aP Y b a L)
private lemma aS {b : Type*} (Y : lP (ℤ → b)) (a : (ℤ → b) → ℝ) : dN Y a ≤ dT Y a :=
  (aQ Y a).trans
    (aR Y a)
/-- Universal monotonicity and convergence relations linking lower, intrinsic, return, and upper
topological and Gurevich pressures for any forbidden-word and transition presentations. -/
theorem pressure_approximation_inequalities {α : Type*} {X : Set (ℤ → α)}
    {F : ℕ → List α} {T : ℕ → List α × α} {N : α → ℕ} (φ : (ℤ → α) → ℝ)
    (hF : IsForbiddenPresentation X F) (hT : IsTransitionPresentation X T N) :
    (⨆ n : ℕ, gurevichPressure (lowerShift T n) φ) ≤
        (⨆ n : ℕ, topPressure (lowerShift T n) φ) ∧
      (⨆ n : ℕ, topPressure (lowerShift T n) φ) ≤ topPressure X φ ∧
      topPressure X φ ≤ (⨅ n : ℕ, topPressure (upperShift F n) φ) ∧
      (⨆ n : ℕ, gurevichPressure (lowerShift T n) φ) ≤ gurevichPressure X φ ∧
      gurevichPressure X φ ≤ returnGurevichPressure X φ ∧
      returnGurevichPressure X φ ≤ topPressure X φ ∧
      gurevichPressure X φ ≤ (⨅ n : ℕ, gurevichPressure (upperShift F n) φ) ∧
      (⨅ n : ℕ, gurevichPressure (upperShift F n) φ) ≤
        (⨅ n : ℕ, topPressure (upperShift F n) φ) ∧
      Tendsto (fun n : ℕ => topPressure (lowerShift T n) φ) atTop
        (nhds (⨆ n : ℕ, topPressure (lowerShift T n) φ)) ∧
      Tendsto (fun n : ℕ => gurevichPressure (upperShift F n) φ) atTop
        (nhds (⨅ n : ℕ, gurevichPressure (upperShift F n) φ)) := by
 have b:∀ n,dQ T n⊆X:=fun n x f=> (hT.2 x).mpr fun j=>let ⟨i,_,h⟩:=f j;⟨i,h⟩
 have a:∀ n,X⊆dM F n:=fun n x f i _=>(hF.2 x).mp f i
 have c:mv (fun n=>dT (dQ T n) φ):=fun m n e=>
  aJ (show dQ T m⊆dQ T n from fun _ f j=> let ⟨i,g,h⟩:=f j;⟨i,eO g e,h⟩) φ
 have d:Antitone (fun n=>dN (dM F n) φ):=fun m n e=>
  aM (show dM F n⊆dM F m from fun _ f i g=> f i (eO g e)) φ
 exact⟨kN fun n=>aS _ φ,fx fun n=>aJ (b n) φ,le_iInf fun n=>aJ (a n) φ,fx fun n=>aM (b n) φ,aQ X φ,
  aR X φ,
  le_iInf fun n=>aM (a n) φ,
  iInf_mono fun n=>aS _ φ,
  iY c,
  jS d⟩
private abbrev mI:=@pressure_approximation_inequalities
private lemma aT {o : Type*} {X Y : lP (ℤ → o)} {T : ℕ → e7 o × o} {N : o → ℕ} (B : ea X T N)
 (q : Y ⊆ X) (A : fw o) (p : ∀ x ∈ Y, ∀ j : ℤ, x j ∈ A) : ∃ n : ℕ, Y ⊆ dQ T n := by
 classical
 let M:ℕ:=A.sup N;let P:lP (Fin (M+1)→A):= {f|∃ x∈Y,∃ j:ℤ,∀ r:Fin (M+1),x (j-(M:ℤ)+(r.1:ℤ))=(f r).1}
 have k:∀ f:Fin (M+1)→A,∃ n:ℕ,f∈P →
   ∀ x∈Y,∀ j:ℤ,(∀ r:Fin (M+1),x (j-(M:ℤ)+(r.1:ℤ))=(f r).1)→ ∃ i<n,ef (T i) x j:=by
  intro f;by_cases z:f∈P
  · rcases z with⟨l,g,c,d⟩;rcases(B.2 l).mp (q g) c with⟨a,w,v,e⟩
    refine⟨a+1,fun _ x _ j m=>⟨a,fE a,w,?_,?_⟩⟩
    · have C:(T a).1.length≤M:=(B.1 a).2.trans (fG (e▸p l g c));intro r
      have s:M-(T a).1.length+r.1<M+1:=by omega
      let b:Fin (M+1):=⟨M-(T a).1.length+r.1,s⟩;have y:j-((T
       a).1.length:ℤ)+(r.1:ℤ)=j-(M:ℤ)+(b.1:ℤ):=(by simp only[b];omega);have u:c-((T
       a).1.length:ℤ)+(r.1:ℤ)=c-(M:ℤ)+(b.1:ℤ):=(by simp only[b];omega);rw[y,m b,←d b,←u,v r]
    · let b:Fin (M+1):=⟨M,fE M⟩;have y:j=j-(M:ℤ)+(b.1:ℤ):=by simp only[b];omega
      have u:c=c-(M:ℤ)+(b.1:ℤ):=by simp only[b];omega
      rw[y,m b,←d b,←u,e]
  · exact⟨0,fun h=>(z h).elim⟩
 choose nf hnf using k
 refine⟨Finset.univ.sup nf,fun x t j=>?_⟩
 let f:Fin (M+1)→A:=fun r=>⟨x (j-(M:ℤ)+(r.1:ℤ)),p x t _⟩
 rcases hnf f ⟨x,t,j,fun _=>rfl⟩ x t j (fun _=>rfl) with⟨i,E,D⟩
 exact⟨i,eO E (fG (Finset.mem_univ f)),D⟩
/-- Presentation invariance of lower pressure limits: any two symbol-wise bounded-memory
transition presentations of the same subshift `X` yield identical lower topological and Gurevich
pressure limits for every potential `φ`. -/
theorem lower_limit_presentation_invariance {α : Type*} {X : Set (ℤ → α)}
    {T₁ T₂ : ℕ → List α × α} {N₁ N₂ : α → ℕ} (φ : (ℤ → α) → ℝ)
    (hT₁ : IsTransitionPresentation X T₁ N₁) (hT₂ : IsTransitionPresentation X T₂ N₂) :
    (⨆ n : ℕ, topPressure (lowerShift T₁ n) φ) =
        (⨆ n : ℕ, topPressure (lowerShift T₂ n) φ) ∧
      (⨆ n : ℕ, gurevichPressure (lowerShift T₁ n) φ) =
        (⨆ n : ℕ, gurevichPressure (lowerShift T₂ n) φ) := by
 classical
 have a:∀{c e:ℕ→e7 α × α}{k l:α→ℕ},ea X c k→ea X e l → ∀ n:ℕ,∃ m:ℕ,dQ c n⊆dQ e m:=by
  intro c e k l d h n
  refine aT h (fun x g=>(d.2 x).mpr fun j=>let ⟨i,_,b⟩:=g j;⟨i,b⟩)
   ((dI n).image fun i=>(c i).2) fun x g j=>?_
  rcases g j with⟨i,o, -, -,f⟩;exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr o,f.symm⟩
 refine⟨fB (fx fun n=>?_) (fx fun n=>?_),fB (fx fun n=>?_) (fx fun n=>?_)⟩
 · rcases a hT₁ hT₂ n with⟨m,b⟩;exact il m (aJ b φ)
 · rcases a hT₂ hT₁ n with⟨m,b⟩;exact il m (aJ b φ)
 · rcases a hT₁ hT₂ n with⟨m,b⟩;exact il m (aM b φ)
 · rcases a hT₂ hT₁ n with⟨m,b⟩;exact il m (aM b φ)
private lemma aU {c : Type*} (g : c → ic) (L : ℕ) :
 (∑' w : {w : e7 c // w.length = L}, (w.1.map g).prod) = (∑' a : c, g a) ^ L := by
 induction L with
 | zero=>
  rw[tsum_eq_single (⟨[],rfl⟩:{w:e7 c//w.length=0}) fun w f=> (f (f6 (jn w.2))).elim]
  simp only[ib,g8,kf]
 | succ L ih=>
  let e:c × {w:e7 c//w.length=L}≃{w:e7 c//w.length=L+1}:=
   { toFun:=fun⟨a,w⟩=>⟨a ::w.1,by simp only[eW,w.2]⟩,
     invFun:=fun w=>match w with | ⟨a ::u,h⟩=>⟨a,⟨u,Nat.succ.inj h⟩⟩,
     left_inv:=fun⟨_,_⟩=>rfl,
     right_inv:=fun w=>by rcases w with⟨_|⟨a,u⟩,h⟩;· cases h
                          rfl }
  rw[←e.tsum_eq,kj]
  have d:∀ a:c,(∑' w:{w:e7 c//w.length=L},((e (a,w)).1.map g).prod)=g a*(∑' b:c,g b)^L:=fun a=>by
   have f:∀ w:{w:e7 c//w.length=L},((e (a,w)).1.map g).prod=g a*(w.1.map g).prod:=fun _=>rfl
   simp_rw[f];rw[f2,ih]
  simp_rw[d];rw[lo,hW]
private lemma aV {c : Type*} (Y : lP (ℤ → c)) {e : (ℤ → c) → ℝ}
 {s : c → ℝ} (h : ∀ x, e x ≤ s (x 0)) (w : e7 c) :
 dU Y e w ≤ (w.map fun a => ofReal (exp (s a))).prod := by
 have b:∀ u:e7 c,ofReal (exp (∑ i:Fin u.length,s (u.get i)))=
   (u.map fun a=>ofReal (exp (s a))).prod:=by
  intro u;induction u with
  | nil=>
    simp only[List.length_nil,Finset.univ_eq_empty,Finset.sum_empty,iI,
    k7,ib,g8]
  | cons a u ih=>
   have d:(∑ i:Fin (a ::u).length,s ((a ::u).get i))=
     s a+∑ i:Fin u.length,s (u.get i):=Fin.sum_univ_succ _
   rw[d,fN,fl (eE _).le,iv,iO,←ih]
 refine fx fun x=>fx fun _=>fx fun f=>?_
 refine(eM (f8.mpr ?_)).trans (b w).le
 dsimp only[dH,birkhoffSum];rw[←Fin.sum_univ_eq_sum_range (fun k=>e (dP^[k] x)) w.length]
 refine Finset.sum_le_sum fun i _=>?_
 have g:=h (dP^[i.1] x);rw[aa] at g;rwa[f i] at g
private lemma aW {b : Type*} (Y : lP (ℤ → b)) {d : (ℤ → b) → ℝ}
 {s : b → ℝ} (g : ∀ x, d x ≤ s (x 0)) (c : Summable (fun a => exp (s a))) (L : ℕ) :
 dY Y d L ≤ ofReal ((∑' a : b, exp (s a)) ^ L) := by
 have e:(∑' a:b,ofReal (exp (s a)))=
   ofReal (∑' a:b,exp (s a)):=
  (gD (fun a=>(eE _).le) c).symm
 have f:0≤∑' a:b,exp (s a):=jH fun _=>(eE _).le
 calc
   dY Y d L
   ≤ ∑' w:{w:e7 b//w.length=L},
     (w.1.map fun a=>ofReal (exp (s a))).prod:=
    fA fun w=>aV Y g w.1
  _ =(∑' a:b,ofReal (exp (s a)))^L:=aU _ L
  _ = ofReal ((∑' a:b,exp (s a))^L):=by rw[e,k8 f]
private lemma aX {d : Type*} [Nonempty d] (Y : lP (ℤ → d))
 {f : (ℤ → d) → ℝ} {s : d → ℝ} (g : ∀ x, f x ≤ s (x 0)) (b : Summable (fun a => exp (s a))) :
 dT Y f ≤ ((log (∑' a : d, exp (s a)) : ℝ) : fW) := by
 let c:d:=Nonempty.some ‹_›
 have e:0<∑' a:d,exp (s a):= b.tsum_pos (fun _=>(eE _).le) c (eE (s c));refine aD fr (fc fun L=>?_)
 rw[g6,fZ,iz e];exact aW Y g b L
private lemma aY {p w Z : ℝ} (e : 0 < p) (g : 0 < w) (f : 0 < Z) :
 dJ p + p * log w ≤ p * log Z + w / Z - p := by
 have a:0<w/(p*Z):=gW g (iL e f);have c:=iB a;rw[jj g.ne' (iL e f).ne',ji e.ne' f.ne'] at c
 have b:=eI c e.le
 have d:p*(w/(p*Z)-1)=w/Z-p:=(by rw[mD,gv,mul_div_assoc',mul_div_mul_left w Z e.ne']);rw[d] at b
 dsimp only[dJ,negMulLog];linarith only[b]
private lemma aZ {g : Type*} [gM g] {a : g7 (ℤ → g)} (e : Measure.map dP a = a) {c : (ℤ → g) → ℝ}
 (j : gi c a) (L : ℕ) : ∫ x, dH c L x ∂a = (L : ℝ) * ∫ x, c x ∂a := by
 have d:∀ k:ℕ,Measure.map (dP^[k]) a=a:=by
  intro k;induction k with
  | zero=>simp only[hX,Measure.map_id]
  | succ k ih=>rw[i4,←jX ac (ac.iterate k),ih,e]
 have b:∀ k:ℕ,gi (fun x=>c (dP^[k] x)) a:=fun k=>by
  have f:gi c (Measure.map (dP^[k]) a):=by rwa[d k]
  exact f.comp_measurable (ac.iterate k)
 dsimp only[dH,birkhoffSum];rw[integral_finsetSum _ fun k _=>b k]
 have l:∀ k:ℕ,∫ x,c (dP^[k] x) ∂a=∫ x,c x ∂a:=fun k=>by
  have h:lY c (Measure.map (dP^[k]) a):=(by rw[d k];exact j.aestronglyMeasurable)
  have f:=integral_map (ac.iterate k).aemeasurable h;rw[d k] at f;exact f.symm
 simp only[l,Finset.sum_const,Finset.card_range,fo]
private lemma a0 {c : Type*} [gM c] {a : g7 (ℤ → c)} (b : Measure.map dP a = a) {d : (ℤ → c) → ℝ}
 (g : gi d a) (L : ℕ) : gi (dH d L) a := by
 have e:∀ k:ℕ,Measure.map (dP^[k]) a=a:=by
  intro k;induction k with
  | zero=>simp only[hX,Measure.map_id]
  | succ k ih=>rw[i4,←jX ac (ac.iterate k),ih,b]
 refine integrable_finsetSum _ fun k _=>?_
 have f:gi d (Measure.map (dP^[k]) a):=by rwa[e k]
 exact f.comp_measurable (ac.iterate k)
private lemma a1 {a : Type*} (L : ℕ) : (⋃ w : {w : e7 a // w.length = L}, dG w.1) = er := by
 ext x;simp only[iN,Set.mem_univ,iff_true];exact⟨⟨au x 0 L,av x 0 L⟩,aw x 0 L⟩
private lemma a2 {α : Type*} [Countable α] [gM α]
 [gR α] {X : lP (ℤ → α)} {μ : g7 (ℤ → α)} {a : (ℤ → α) → ℝ} (m : ek X μ) (A : gi a μ) {L : ℕ}
 (t : dY X a L ≠ ⊤) : dW μ L ≠ ⊤ ∧ (dW μ L).toReal + (L : ℝ) * ∫ x, a x ∂μ ≤
 log (dY X a L).toReal := by
 have:eY μ:=m.1
 have:Countable {w:e7 α//w.length=L}:=inferInstance
 have d:HasSum (fun w:{w:e7 α//w.length=L}=>μ.real (dG w.1)) 1:=by
  have k:=lx (μ:=μ) (ay (α:=α) L) fun w=>ar w.1;rw[a1,measure_univ] at k
  have q:∀ w:{w:e7 α//w.length=L},μ (dG w.1)≠⊤:= fun _=>iQ μ _
  have n:(∑' i:{w:e7 α//w.length=L},μ (dG i.1))≠⊤:=(by rw[←k];exact mf);have p:=kB n
  have G:(∑' x:{w:e7 α//w.length=L},(μ (dG x.1)).toReal)=1:=(by rw[←kk q,←k,k9]);rwa[G] at p
 obtain⟨v,z⟩:∃ w:{w:e7 α//w.length=L},0<μ.real (dG w.1):=by
  by_contra k
  have I:∀ w:{w:e7 α//w.length=L},μ.real (dG w.1)=0:=fun w=> fB (not_lt.mp fun h=>k ⟨w,h⟩) fh
  have:(1:ℝ)=0:=d.unique (by simpa only[I] using hasSum_zero)
  norm_num at this
 have o:∀ w:{w:e7 α//w.length=L},0<μ.real (dG w.1)→
   0<(dU X a w.1).toReal ∧ ∫ x in dG w.1,dH a L x ∂μ ≤ μ.real (dG w.1)*log (dU X a w.1).toReal:=by
  intro w n;have k:dU X a w.1≠⊤:= fR t (jx w);have K:(X∩dG w.1).Nonempty:=by
   by_contra q
   rw[Set.not_nonempty_iff_eq_empty] at q;have s:dG w.1⊆Xᶜ:=fun x y B=> Set.notMem_empty x (q▸⟨B,
    y⟩);have I:μ (dG w.1)=0:=jw s m.2.1;simp only[gL,I,j9,lt_self_iff_false] at n
  rcases K with⟨D,y,s⟩;have q:0<(dU X a w.1).toReal:=by
   refine im (ne_of_gt ?_) k
   exact eO (io.mpr (eE _)) (gT D y (il s f7))
  refine⟨q,?_⟩
  have H:∀ᵐ x ∂μ.restrict (dG w.1),dH a L x≤log (dU X a w.1).toReal:=by
   rw[ae_restrict_iff' (ar w.1)]
   have C:∀ᵐ x ∂μ,x∈X:=(by rw[ae_iff];exact m.2.1);filter_upwards[C] with x B hxc
   have J:ofReal (exp (dH a L x))≤dU X a w.1:=by
    have p:ofReal (exp (dH a w.1.length x))≤dU X a w.1:= gT x B (il hxc f7);rwa[w.2] at p
   have E:exp (dH a L x)≤(dU X a w.1).toReal:=(by rw[←fk (eE _).le];exact ga k J)
   exact(gp (dH a L x)).symm.trans_le (ie (eE _) E)
  have B:=setIntegral_mono_ae_restrict (a0 m.2.2 A L).integrableOn (integrableOn_const (iQ μ _)) H
  rwa[setIntegral_const,jb] at B
 set Z:ℝ:=(dY X a L).toReal
 have j:0<Z:=eO (o v z).1 (ga t (jx v));have M:gi (dH a L) μ:=a0 m.2.2 A L
 have g:HasSum (fun w:{w:e7 α//w.length=L}=> ∫ x in dG w.1,dH a L x ∂μ) ((L:ℝ)*∫ x,a x ∂μ):=by
  have p:=MeasureTheory.hasSum_integral_iUnion (fun w:{w:e7 α//w.length=L}=>ar w.1)
   (ay L) M.integrableOn
  rwa[a1,Measure.restrict_univ,aZ m.2.2 A L] at p
 have b:∀ S:fw {w:e7 α//w.length=L},
   ∑ w∈S,dJ (μ.real (dG w.1))+ ∑ w∈S,∫ x in dG w.1,dH a L x ∂μ ≤
    (∑ w∈S,μ.real (dG w.1))*log Z+1 - ∑ w∈S,μ.real (dG w.1):=by
  intro S
  have k:∑ w∈S,(dJ (μ.real (dG w.1))+ ∫ x in dG w.1,dH a L x ∂μ)≤
    ∑ w∈S,(μ.real (dG w.1)*log Z + (dU X a w.1).toReal/Z-μ.real (dG w.1)):=by
   refine Finset.sum_le_sum fun w _=>?_
   by_cases n:0<μ.real (dG w.1)
   · rcases o w n with⟨s,q⟩;exact(gU q _).trans (aY n s j)
   · have q:μ.real (dG w.1)=0:= fB (not_lt.mp n) fh
     have s:μ (dG w.1)=0:=(measureReal_eq_zero_iff (h:=iQ μ _)).mp q
     simp only[q,gA,Measure.restrict_eq_zero.mpr s,integral_zero_measure,eP,ly,mn];exact gx lD j.le
  rw[lp] at k;refine k.trans ?_
  simp only[Finset.sum_sub_distrib,lp,←Finset.sum_mul,←Finset.sum_div]
  have q:∑ w∈S,(dU X a w.1).toReal≤Z:=by
   rw[←ENNReal.toReal_sum fun w _=>fR t (jx w)];exact ga t (kS S)
  have s:(∑ w∈S,(dU X a w.1).toReal)/Z≤1:=(div_le_one j).mpr q;linarith only[s]
 have e:∀ w:{w:e7 α//w.length=L},
   0≤dJ (μ.real (dG w.1)):=fun w=>
  f3 fh gy
 have f:Summable (fun w:{w:e7 α//w.length=L}=> dJ (μ.real (dG w.1))):=by
  have s:Summable (fun w:{w:e7 α//w.length=L}=> ‖∫ x in dG w.1,dH a L x ∂μ‖):=g.summable.norm
  refine summable_of_sum_le e (c:=|log Z|+1 +
   ∑' w:{w:e7 α//w.length=L},‖∫ x in dG w.1,dH a L x ∂μ‖) fun S=>?_
  have B:=b S;have y:∑ w∈S,μ.real (dG w.1)≤1:= sum_le_hasSum S (fun _ _=>fh) d
  have q:0≤∑ w∈S,μ.real (dG w.1):= Finset.sum_nonneg fun _ _=>fh
  have n:(∑ w∈S,μ.real (dG w.1))*log Z≤|log Z|:=by
   calc
     (∑ w∈S,μ.real (dG w.1))*log Z
     ≤(∑ w∈S,μ.real (dG w.1))*|log Z|:= eI (le_abs_self _) q
    _ ≤ 1*|log Z|:=fJ y (lM _)
    _ = |log Z|:=g6 _
  have k :-(∑' w:{w:e7 α//w.length=L},‖∫ x in dG w.1,dH a L x ∂μ‖)≤
    ∑ w∈S,∫ x in dG w.1,dH a L x ∂μ:=by
   have p:∑ w∈S, -(∫ x in dG w.1,dH a L x ∂μ)≤
     ∑ w∈S,‖∫ x in dG w.1,dH a L x ∂μ‖:=
    Finset.sum_le_sum fun w _=>neg_le_abs _
   have G:∑ w∈S,‖∫ x in dG w.1,dH a L x ∂μ‖ ≤
     ∑' w:{w:e7 α//w.length=L},‖∫ x in dG w.1,dH a L x ∂μ‖:=
    s.sum_le_tsum S fun _ _=>norm_nonneg _
   rw[Finset.sum_neg_distrib] at p;linarith only[p,G]
  linarith only[B,q,n,k]
 have l:dW μ L=ofReal
   (∑' w:{w:e7 α//w.length=L},dJ (μ.real (dG w.1))):=
  (gD e f).symm
 refine⟨l▸fz,?_⟩
 rw[l,fk (jH e)];have u:=f.hasSum.add g
 have F:Tendsto (fun S:fw {w:e7 α//w.length=L}=> (∑ w∈S,μ.real (dG w.1))*log Z+1 -
    ∑ w∈S,μ.real (dG w.1)) gf (nhds (log Z)):=by
  rw[HasSum,SummationFilter.unconditional_filter] at d
  have h:=((d.mul_const (log Z)).add_const 1).sub d;simpa only[g6,add_sub_cancel_right] using h
 rw[HasSum,SummationFilter.unconditional_filter] at u
 refine le_of_tendsto_of_tendsto u F (fc fun S=>?_)
 dsimp only;rw[lp];exact b S
/-- Universal Gibbs-Jensen half of the countable-alphabet variational principle: under uniform
one-symbol exponential summability, every shift-invariant probability measure on `X` with
integrable `φ` has finite Kolmogorov-Sinai entropy and free energy at most `topPressure X φ`, so
`variationalPressure X φ ≤ topPressure X φ < ⊤`. -/
theorem variational_le_topPressure {α : Type*} [Countable α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (X : Set (ℤ → α)) {φ : (ℤ → α) → ℝ}
    (hsum : IsUniformlyOneSummable φ) :
    (∀ μ : Measure (ℤ → α), IsShiftInvariantProb X μ → Integrable φ μ →
      ksEntropy μ < ⊤ ∧
        (ksEntropy μ).toEReal + ((∫ x, φ x ∂μ : ℝ) : EReal) ≤ topPressure X φ) ∧
      variationalPressure X φ ≤ topPressure X φ ∧
      topPressure X φ < ⊤ := by
 rcases hsum with⟨s,A,p⟩;have e:dT X φ<⊤:= gE (aX X A p) (iJ _)
 have a:∀ L:ℕ,dY X φ L≠⊤:=fun L=> fR fz (aW X A p L)
 have g:∀ μ:g7 (ℤ→α),ek X μ→gi φ μ → eg μ<⊤ ∧ (eg μ).toEReal+((∫ x,φ x ∂μ:ℝ):fW)≤dT X φ:=by
  intro μ d h;have C:=(a2 d h (a 1)).1;have c:eg μ<⊤:=by
   refine gE (iInf_le (fun L:{L:ℕ//0<L}=>dW μ L.1/(L.1:ic)) ⟨1,Nat.one_pos⟩) ?_
   simpa only[iR,div_one] using C.lt_top
  refine⟨c,?_⟩
  have j:(eg μ).toEReal=((eg μ).toReal:fW):=(j4 c.ne).symm;rw[j,←my]
  refine gC ((eventually_gt_atTop (0:ℕ)).mono fun L l=>?_).frequently
  rcases a2 d h (a L) with⟨y,n⟩;have k:(eg μ).toReal≤(dW μ L).toReal/(L:ℝ):=by
   have b:eg μ≤dW μ L/(L:ic):=iInf_le (fun m:{m:ℕ//0<m}=>dW μ m.1/(m.1:ic)) ⟨L,l⟩
   have f:dW μ L/(L:ic)≠⊤:= la y (iZ.mpr l.ne');refine(ga f b).trans ?_
   rw[lb,iK]
  have v:(0:ℝ)<(L:ℝ):=gB.mpr l
  have t:(dW μ L).toReal/(L:ℝ)+∫ x,φ x ∂μ ≤ log (dY X φ L).toReal/(L:ℝ):=by
   rw[g9 v]
   have:((dW μ L).toReal/(L:ℝ)+∫ x,φ x ∂μ)*(L:ℝ)=(dW μ L).toReal+(L:ℝ)*∫ x,φ x ∂μ:=by
    rw[mE,div_mul_cancel₀ _ v.ne',kg]
   linarith only[n,this]
  have o:dY X φ L≠0:=by
   intro B
   have:eY μ:=d.1
   have z:X.Nonempty:=by
    by_contra b
    rw[Set.not_nonempty_iff_eq_empty] at b
    have:=d.2.1;rw[b,Set.compl_empty,measure_univ] at this;exact jI this
   rcases z with⟨b,l⟩;let f:{w:e7 α//w.length=L}:=⟨au b 0 L,av b 0 L⟩
   have q:ofReal (exp (dH φ f.1.length b))≤
     dU X φ f.1:=
    gT b l (il (aw b 0 L) f7)
   have u:0<dY X φ L:=eO (io.mpr (eE _)) (q.trans (jx f));exact u.ne' B
  simp only[erealLogDiv,o,a L,↓reduceIte,fI];exact(add_le_add_left k _).trans t
 refine⟨g,fx fun μ=>fx fun⟨d,h⟩=>(g μ d h).2,e⟩
private abbrev mJ:=@variational_le_topPressure
private lemma a3 {a : Type*} (x : ℤ → a) (j : ℤ) (L k : ℕ) (hk : k < (au x j L).length) :
 (au x j L)[k]'hk = x (j + (k : ℤ)) := by simp only[au,gs]
private lemma a4 {d : Type*} (x : ℤ → d) (j : ℤ) (a b : ℕ) :
 au x j (a + b) = au x j a ++ au x (j + (a : ℤ)) b := by
 refine fa (by simp[av]) fun k e _=>?_
 rw[a3];by_cases c:k<a
 · rw[eF (by simp[av,c]),a3]
 · rw[eH (by simp[av];omega),a3];simp only[av];congr 1;omega
private lemma a5 {b : Type*} (F : ℕ → e7 b) : Antitone (dM F) := fun _ _ a _ d i c => d i (eO c a)
private lemma a6 {b : Type*} (T : ℕ → e7 b × b) : mv (dQ T) :=
  fun _ _ a _ d j => let ⟨i, c, e⟩ := d j; ⟨i, eO c a, e⟩
private lemma a7 {d : Type*} (F : ℕ → e7 d) (n : ℕ) (x : ℤ → d) : x ∈ dM F n ↔ dP x ∈ dM F n :=
  ⟨fun c i a b => c i a ((ak _ x).mp b),
    fun c i a b => c i a ((ak _ x).mpr b)⟩
private lemma a8 {d : Type*} (c : (ℤ → d) → ℝ) (a b : ℕ) (x : ℤ → d) :
 dH c (a + b) x = dH c a x + dH c b (dP^[a] x) := by
 simp only[birkhoffSum,Finset.sum_range_add]
 exact fD (dH c a x+·) (eS rfl fun k _=>by
  rw[kl a k,i5])
private noncomputable def a9 {a : Type*} [Nonempty a] (w : e7 a) (j : ℤ) : a :=
  if h : w.length = 0 then Nonempty.some ‹_›
  else w.get ⟨(j % (w.length : ℤ)).toNat, by
    have b : (0 : ℤ) < (w.length : ℤ) := by omega
    have := fV j b; have := fi j b.ne'; omega⟩
private lemma ba {a : Type*} [Nonempty a] (w : e7 a) (b : 0 < w.length) :
 dP^[w.length] (a9 w) = a9 w := by ext j;simp only[a9,b.ne',↓reduceDIte,aa,lc]
private lemma bb {d : Type*} {x : ℤ → d} {L : ℕ}
 (a : dP^[L] x = x) (_ : 0 < L) (j : ℤ) : x j = x (j % (L : ℤ)) := by
 have b:∀ q:ℤ,x (j % (L:ℤ)+q*(L:ℤ))=x (j % (L:ℤ)):=fun q=>by
  induction q using Int.induction_on with
  | zero=>simp
  | succ k ih=>
   have:=jC a (j % (L:ℤ)+(k:ℤ)*(L:ℤ))
   simp only[aa] at this
   rwa[show j % (L:ℤ)+((k:ℤ)+1)*(L:ℤ)= j % (L:ℤ)+(k:ℤ)*(L:ℤ)+(L:ℤ) by ring,this]
  | pred k ih=>
   have:=jC a (j % (L:ℤ)+(-(k:ℤ)-1)*(L:ℤ))
   simp only[aa,show j % (L:ℤ)+(-(k:ℤ)-1)*(L:ℤ)+(L:ℤ)= j % (L:ℤ)+(-(k:ℤ))*(L:ℤ) by ring] at this
   exact this.symm.trans ih
 have c:=(Int.ediv_mul_add_emod j (L:ℤ)).symm;rw[add_comm] at c;conv_lhs=>rw[c];exact b (j/(L:ℤ))
private lemma bc {Z : ℕ → ic} {C r : ℝ} (b : 0 < C) (a : 0 < r)
 (h : ∀ᶠ L in gf, Z L ≤ ofReal (C * r ^ L)) : ed Z ≤ ((log r : ℝ) : fW) :=
  aD b (h.mono fun L c => by
    simpa only [fZ, iz a] using c)
private lemma bd {Z : ℕ → ic} {C r : ℝ} (c : 0 < C) (b : 0 < r)
 (h : ∀ᶠ L in gf, ofReal (C * r ^ L) ≤ Z L) (_ : ∀ᶠ L in gf, Z L ≠ ⊤) :
 ((log r : ℝ) : fW) ≤ ed Z := by
 rcases(js.mp h) with⟨L₀,a⟩
 exact aG c (L₀:=L₀) fun L d=>by
  simpa only[fZ,iz b] using a L d
private lemma be {b d : ℕ → ic} (g : ℕ) {c : ℝ} (F : 0 < c)
 (h : ∀ᶠ L in gf, ofReal c * b L ≤ d (L + g)) : ed b ≤ ed d := by
 refine jd fun r G=>?_
 induction r using EReal.rec with
 | bot=>exact ke
 | top=>exact absurd G not_top_lt
 | coe a=>
  rcases js.mp h with⟨t,n⟩
  have f:=(jV (hu:=by isBoundedDefault) G).and_eventually (eV (max t 1));let e:ℝ:=c*exp (-(g:ℝ)*|a|)
  have q:0<e:=by positivity
  have B:∃ᶠ N:ℕ in gf,ofReal (e*exp ((N:ℝ)*a))≤d N:=by
   rw[jr] at f ⊢;intro x;rcases f x with⟨L,O,p,A⟩;refine⟨L+g,by omega,?_⟩
   have m:b L≠0:=fun J=>by simp[erealLogDiv,J] at p
   have w:ofReal (exp ((L:ℝ)*a))≤b L:=by
    by_cases k:b L=⊤;· rw[k];exact le_top
    · have E:(0:ℝ)<(L:ℝ):=gB.mpr (by omega)
      simp only[erealLogDiv,m,k,↓reduceIte,iA,lt_div_iff₀ E] at p;rw[←hY k]
      exact eM ((km (im m k)).mp (by rwa[kg] at p)).le
   refine iF ?_ ((mul_le_mul_right w _).trans (n L (le_of_max_le_left A)))
   rw[←fl F.le];refine eM ?_
   dsimp only[e];push_cast;rw[gY,←fN]
   exact eI (f8.mpr (by
    have:=eI (le_abs_self a) (eU g)
    linarith only[this])) F.le
  refine jd fun s H=>?_
  induction s using EReal.rec with
  | bot=>exact ke
  | top=>exact absurd H (iJ a).not_gt
  | coe j=>
   have D:j<a:=iA.mp H;obtain⟨l,o⟩:=jk (max 1 (-log e/(a-j)))
   refine gC ((B.and_eventually (eV (max l 1))).mono fun N ⟨u,I⟩=>?_)
   have C:(0:ℝ)<(N:ℝ):=gB.mpr (by omega);have z:0<d N:=eO (io.mpr (by positivity)) u
   by_cases k:d N=⊤
   · simp[erealLogDiv,k]
   · simp only[erealLogDiv,z.ne',k,↓reduceIte,fI,g9 C];have y:=ga k u;rw[fk (by positivity)] at y
     have v:=ie (by positivity) y;rw[ji q.ne' (eE _).ne',gp] at v
     have K:=(gQ (by linarith:0<a-j)).mp ((fg _ _).trans o)
     have M:(l:ℝ)≤(N:ℝ):=mw.mpr (le_of_max_le_left I);nlinarith only[v,K,M,D]
private lemma bf {d : Type*} {b c : lP (ℤ → d)} (h : b ⊆ c)
 (e : (ℤ → d) → ℝ) (a : d) (L : ℕ) : d7 b e a L ≤ d7 c e a L :=
  fA fun _ => kN fun _ => fx fun f => il (h f) f7
private lemma bg {e : Type*} {b c : lP (ℤ → e)} (h : b ⊆ c) (d : (ℤ → e) → ℝ) : eb b d ≤ eb c d :=
  kN fun a => aC (fc fun L => bf h d a L)
private lemma bh {c : Type*} (Y : lP (ℤ → c)) (b : (ℤ → c) → ℝ) (a : c) {L : ℕ} (d : 0 < L) :
 dR Y b a L ≤ dY Y b L := (aO Y b a d).trans (aP Y b a L)
private lemma bi {α : Type*} [Countable α] [gM α] [gR α] {μ : g7 (ℤ → α)} [eY μ] (L : ℕ) :
 (∑' w : {w : e7 α // w.length = L}, μ (dG w.1)) = 1 := by
 have:Countable {w:e7 α//w.length=L}:=Subtype.countable
 rw[←lx (ay (α:=α) L) fun w=>ar w.1,a1 L,measure_univ]
private lemma bj {h : Type*} [g3 h] [jh h] {Y : lP (ℤ → h)} (b : ∀ x, x ∈ Y ↔ dP x ∈ Y)
 (j : ∀ u v : e7 h, u ≠ [] → v ≠ [] → ex Y u → ex Y v →
 ∃ M : ℕ, ∀ g ≥ M, ∃ z ∈ Y, dX u z 0 ∧ dX v z ((u.length + g : ℕ) : ℤ)) : en Y := by
 intro U V J I ⟨x,hxY,hxU⟩ ⟨y,hyY,hyV⟩;rw[isOpen_pi_iff] at J I;rcases J x hxU with⟨H,fu,E,s⟩
 rcases I y hyV with⟨K,fv,q,t⟩;let R:ℕ:=H.sup Int.natAbs+K.sup Int.natAbs
 have o:∀ i∈H, -(R:ℤ)≤ i∧i≤(R:ℤ):=fun i c=>by
  have:i.natAbs≤R:=(fG c).trans (Nat.le_add_right _ _);omega
 have n:∀ i∈K, -(R:ℤ)≤ i∧i≤(R:ℤ):=fun i c=>by
  have:i.natAbs≤R:=(fG c).trans (lZ _ _);omega
 let u:e7 h:=au x (-(R:ℤ)) (2*R+1);let v:e7 h:=au y (-(R:ℤ)) (2*R+1);have a:u.length=2*R+1:=av _ _ _
 have f:v.length=2*R+1:=av _ _ _;have p:u≠[]:=fd (by omega);have k:v≠[]:=fd (by omega)
 have d:ex Y u:=⟨ah (-(R:ℤ)) x,(ai b (-(R:ℤ)) x).mp hxY,(al u x 0 (-(R:ℤ))).mpr (by
   rw[eP];exact aw x (-(R:ℤ)) (2*R+1))⟩
 have e:ex Y v:=⟨ah (-(R:ℤ)) y,(ai b (-(R:ℤ)) y).mp hyY,(al v y 0 (-(R:ℤ))).mpr (by
   rw[eP];exact aw y (-(R:ℤ)) (2*R+1))⟩
 rcases j u v p k d e with⟨M,N⟩;refine⟨M+(2*R+1),fun m hm=>?_⟩
 rcases N (m-(2*R+1)) (by omega) with⟨z,A,F,B⟩;let w:ℤ→h:=ah (R:ℤ) z
 refine⟨w,⟨(ai b (R:ℤ) z).mp A,s fun i c=>?_⟩,t fun i c=>?_⟩
 · have G:=o i c;have C:(i+(R:ℤ)).toNat<2*R+1:=by omega
   have l:=F ⟨(i+(R:ℤ)).toNat,a.symm▸C⟩;have D:w i=x i:=by
    simp only[w,ah,eP,u,au,eC,gs] at l ⊢;rw[show i+(R:ℤ)=(((i+(R:ℤ)).toNat:ℕ):ℤ) by omega,l]
    congr 1;omega
   rw[D];exact(E i c).2
 · have G:=n i c;have C:(i+(R:ℤ)).toNat<2*R+1:=by omega
   have l:=B ⟨(i+(R:ℤ)).toNat,f.symm▸C⟩;have D:(dP^[m] w) i=y i:=by
    rw[aa];simp only[w,ah,a,v,au,eC,gs] at l ⊢
    have L:i+(m:ℤ)+(R:ℤ)=((2*R+1+(m-(2*R+1)):ℕ):ℤ)+(((i+(R:ℤ)).toNat:ℕ):ℤ):=by omega
    rw[L,l];congr 1;omega
   rw[D];exact(q i c).2
private def bk (w : e7 ℕ) : ℕ := w.foldr max 0
private lemma bl {a : ℕ} {w : e7 ℕ} (h : a ∈ w) : a ≤ bk w := by
 induction w with
 | nil=>cases h
 | cons b u ih=>
  simp only[bk,List.foldr_cons];rcases j5.mp h with rfl|c
  · exact Nat.le_max_left _ _
  · exact(ih c).trans (Nat.le_max_right _ _)
private lemma bm (i : ℕ) : ∃ c m d : ℕ, d ≤ m ∧ dO i = (c + 1) :: (dL d 0 ++ [m + 1]) :=
  ⟨i.unpair.1, i.unpair.2.unpair.1, min i.unpair.2.unpair.2 i.unpair.2.unpair.1,
    Nat.min_le_right _ _, rfl⟩
private lemma bn (c m d : ℕ) (a : d ≤ m) : dO (jA c (jA m d)) = (c + 1) :: (dL d 0 ++ [m + 1]) := by
 simp only[renewalForbidden,l0,Nat.min_eq_left a]
private lemma bo : ei dK dO := by
 refine⟨fun i=>by rcases bm i with⟨_,_,_,_,h⟩;rw[h];simp only[
  ne_eq,reduceCtorEq,gu],fun x=>⟨fun N i ⟨j,p⟩=>?_,fun h j l d C B=>?_⟩⟩
 · rcases bm i with⟨c,m,d,B,b⟩;have F:(dO i).length=d+2:=by
    rw[b];simp only[eW,eK,eL,fb]
   have K:=p ⟨0,by omega⟩;have l:=p ⟨d+1,by omega⟩
   have D:(dO i).get ⟨0,by omega⟩=c+1:=(by simp only[eC,b,eR])
   have C:(dO i).get ⟨d+1,by omega⟩=m+1:=(by rw[eC];simp only[b,fX];rw[eH (by simp)];simp)
   have J:x j=c+1:=by simpa only[fQ,gq,D] using K
   have M:x (j+((d+1:ℕ):ℤ))=m+1:=l.trans C;have H:=N (j+((d+1:ℕ):ℤ)) (by omega) (d+1) (by omega)
    (by omega);rw[show j+((d+1:ℕ):ℤ)-((d+1:ℕ):ℤ)=j by omega] at H;omega
 · by_contra q
   have A:∃ c m:ℕ,x (j-(d:ℤ))=c+1∧x j=m+1:=⟨x (j-(d:ℤ))-1,x j-1,by omega,by omega⟩
   rcases A with⟨c,m,hc,L⟩;let P:ℕ:=d-1;have Q:P≤m:=by omega
   have k:∃ r:ℕ,r<d∧x (j-((r+1:ℕ):ℤ))≠0:=⟨d-1,by omega,by rwa[show d-1+1=d by omega]⟩;let
    a:ℕ:=Nat.find k;have e:=mz k;have n:∀ r<a,x (j-((r+1:ℕ):ℤ))=0:=fun r E=> not_not.mp fun
    q=>Nat.find_min k E ⟨je E e.1,q⟩;have g:a≤m:=by omega
   let f:=jA (x (j-((a+1:ℕ):ℤ))-1) (jA m a);have b:=bn (x (j-((a+1:ℕ):ℤ))-1) m a g
   apply h f ⟨j-((a+1:ℕ):ℤ),fun t=>?_⟩
   have v:t.1<a+2:=by
    have o:t.1<(dO f).length:=t.2;have l:(dO f).length=a+2:=by rw[b];simp
    omega
   have z:(dO f).get t =((x (j-((a+1:ℕ):ℤ))-1+1):: (dL a 0++[m+1]))[t.1]'(by simp;omega):=by
    dsimp only[f];simp only[eC,b]
   rw[z];by_cases y:t.1=0
   · have l:x (j-((a+1:ℕ):ℤ))≠0:=e.2;simp only[y,fQ,gq,eR];omega
   · by_cases o:t.1=a+1
     · have s:j-((a+1:ℕ):ℤ)+(t.1:ℤ)=j:=by omega
       rw[s,L];simp only[o,fX,eL,f7,eH,fO,eR]
     · have G:t.1-1<a:=by omega
       have I:a-t.1<a:=by omega
       have s:j-((a+1:ℕ):ℤ)+(t.1:ℤ)=j-((a-t.1+1:ℕ):ℤ):=by omega
       rw[s,n (a-t.1) I];obtain⟨u,O⟩:∃ u,t.1=u+1:=⟨t.1-1,by omega⟩;have w:u<a:=by omega
       simp only[O,fX];rw[eF (by simp[w]),e6]
private lemma bp : ea dK eh renewalMemory := by
 refine⟨fun i=>?_,fun x=>⟨fun p j=>?_,fun h j k d o q=>?_⟩⟩
 · by_cases b:i % 2=0
   · simp only[renewalTransition,b,↓reduceIte,renewalMemory,ne_eq,reduceCtorEq,gu,eW,fb,f7,and_self]
   · simp only[renewalTransition,b,↓reduceIte,renewalMemory,ne_eq,kP,gb,gu,eL,f7,and_self]
 · cases a:x j with
   | zero=>
    refine⟨2*x (j-1),?_⟩
    have b:2*x (j-1) % 2=0:=lq 2 _;have e:2*x (j-1)/2=x (j-1):=Nat.mul_div_right _ (by omega)
    simp only[MatchesTransitionAt,renewalTransition,b,↓reduceIte,e,ne_eq,reduceCtorEq,gu,eW,fb,
     true_and,a,and_true]
    intro t;simp
   | succ m=>
    refine⟨2*m+1,?_⟩
    have b:(2*m+1) % 2≠0:=by omega
    have e:(2*m+1)/2=m:=by omega
    simp only[MatchesTransitionAt,renewalTransition,b,↓reduceIte,e,ne_eq,kP,gb,gu,
     eL,true_and,a,and_true]
    intro t;have n:t.1<m+1:=by have:=t.2;simp only[eL] at this;exact this
    have f:j-((m+1:ℕ):ℤ)+(t.1:ℤ)=j-((m+1-t.1:ℕ):ℤ):=by omega
    rw[f,p j (by omega) (m+1-t.1) (by omega) (by omega),eC,e6]
 · rcases h j with⟨i, -,c,a⟩;by_cases b:i % 2=0
   · simp only[renewalTransition,b,↓reduceIte] at a;omega
   · simp only[renewalTransition,b,↓reduceIte,eL] at c a;have l:x j-d < i/2+1:=by omega
     have g:=c ⟨x j-d,by simp only[eL];exact l⟩;rw[eC,e6] at g
     rwa[show j-((i/2+1:ℕ):ℤ)+((x j-d:ℕ):ℤ)=j-(d:ℤ) by omega] at g
private lemma br : (fun _ : ℤ => (0 : ℕ)) ∈ dK := fun _ h => (lt_irrefl 0 h).elim
private lemma bs {x y : ℤ → ℕ} (o : x ∈ dK) (k : y ∈ dK)
 (L g : ℕ) (v : e7 ℕ) (l : dX v y 0) (m : bk v ≤ g) : (fun j : ℤ => if j < (L : ℤ) then x j
 else if j < ((L + g : ℕ) : ℤ) then 0
 else if j < ((L + g + v.length : ℕ) : ℤ) then y (j - ((L + g : ℕ) : ℤ)) else 0) ∈ dK := by
 intro j a d e c;dsimp only at a c ⊢;split_ifs at a c with h1 h2 h3
 · rw[fp (by omega)];exact o j a d e c
 · exact(lt_irrefl 0 a).elim
 · by_cases b:j-(d:ℤ)<((L+g:ℕ):ℤ)
   · have h:(j-((L+g:ℕ):ℤ)).toNat<v.length:=by omega
     have f:y (j-((L+g:ℕ):ℤ))=v.get ⟨(j-((L+g:ℕ):ℤ)).toNat,h⟩:=by
      have:=l ⟨(j-((L+g:ℕ):ℤ)).toNat,h⟩
      rwa[show(0:ℤ)+(((j-((L+g:ℕ):ℤ)).toNat:ℕ):ℤ)= j-((L+g:ℕ):ℤ) by omega] at this
     have n:y (j-((L+g:ℕ):ℤ))≤g:= f▸(bl (j0 v _)).trans m;rw[eX (by omega),fp b]
   · rw[eX (by omega),eX b,fp (by omega)];have f:=k (j-((L+g:ℕ):ℤ)) a d e c
     rwa[show j-((L+g:ℕ):ℤ)-(d:ℤ)=j-(d:ℤ)-((L+g:ℕ):ℤ) by omega] at f
 · exact(lt_irrefl 0 a).elim
/-- Full verification of Kempton's Properties (1), (2), and strong history-free (3), together
with `0`-hereditariness and topological mixing of `renewalShift` and every upper approximation
`upperShift renewalForbidden n`. -/
theorem renewalShift_presentations_and_mixing :
    IsSubshift renewalShift ∧
      IsForbiddenPresentation renewalShift renewalForbidden ∧
      IsTransitionPresentation renewalShift renewalTransition renewalMemory ∧
      IsStronglyTransitionMixing renewalShift renewalTransition ∧
      IsHereditaryAt renewalShift 0 ∧
      IsTopologicallyMixing renewalShift ∧
      ∀ n : ℕ, IsTopologicallyMixing (upperShift renewalForbidden n) := by
 have Z:=bo;have Y:=bp;have o:=mH Z Y;have I:IsSubshift dK:=⟨o.1,⟨_,br⟩,o.2.1⟩;have E:ez dK eh:=by
  intro a b w _ ⟨x,F,hxa⟩ ⟨y,H,hyb⟩;have T:0<a.length:=l5.mpr w;let g:ℕ:=max 1 (bk b)
  let u:e7 ℕ:=dL g 0
  let z:ℤ→ℕ:=fun j=>if j<(a.length:ℤ) then x j else if j<((a.length+g:ℕ):ℤ) then 0
   else if j<((a.length+g+b.length:ℕ):ℤ) then y (j-((a.length+g:ℕ):ℤ))
   else 0
  have X:z∈dK:= bs F H a.length g b hyb (Nat.le_max_right 1 _);have h:dX (a++u++b) z 0:=by
   intro i;have q:(a++u++b).length=a.length+g+b.length:=(by simp only[eK,u,eL]);rw[eP,eC]
   by_cases G:i.1<a.length
   · simp only[z,show(i.1:ℤ)<(a.length:ℤ) by omega,↓reduceIte,i6,eF G]
     simpa only[eP,eC] using hxa ⟨i.1,G⟩
   · by_cases S:i.1<a.length+g
     · simp only[z,show ¬((i.1:ℤ)<(a.length:ℤ)) by omega,
        show(i.1:ℤ)<((a.length+g:ℕ):ℤ) by omega,↓reduceIte,
        i6,eH (not_lt.mp G),
        eF (show i.1-a.length<u.length by
         simp only[u,eL];omega),u,e6]
     · have h3:i.1<a.length+g+b.length:=q▸i.2
       simp only[z,show ¬((i.1:ℤ)<(a.length:ℤ)) by omega,
        show ¬((i.1:ℤ)<((a.length+g:ℕ):ℤ)) by omega,
        show(i.1:ℤ)<((a.length+g+b.length:ℕ):ℤ) by omega,↓reduceIte,
        eH (show(a++u).length ≤ i.1 by
         simp only[eK,u,eL];omega)]
       have L:=hyb ⟨i.1-(a.length+g),by omega⟩;simp only[eP,eC,eK,u,eL] at L ⊢
       rwa[show(i.1:ℤ)-((a.length+g:ℕ):ℤ)= ((i.1-(a.length+g):ℕ):ℤ) by omega]
  refine⟨u,⟨z,X,h⟩,fun p O=>?_⟩
  have D:0<p.1:=eO T O;have V:p.1<(a++u++b).length:=p.2
  have hwp:(a++u++b).get p=z (p.1:ℤ):=by simpa only[eP] using(h p).symm
  cases l:(a++u++b).get p with
  | zero=>
   let e:=(a++u++b)[p.1-1]'(by omega);refine⟨2*e,?_⟩
   have Q:2*e % 2=0:=lq 2 e;have R:2*e/2=e:=Nat.mul_div_right e (by omega)
   simp only[renewalTransition,Q,↓reduceIte,R,ne_eq,reduceCtorEq,gu,eW,fb,true_and]
   refine⟨by omega,fa (by
     rw[jL,gk,lj (by omega)]
     simp only[eW,fb];omega)
    fun k U s=>?_,trivial⟩
   have C:k=0:=by simp only[eW,fb] at s;omega
   subst C;simp only[g4,gh,gq,eR,e]
  | succ m=>
   have hpb:a.length+g≤p.1:=by
    by_contra J
    have:z (p.1:ℤ)=0:=by
     dsimp only[z];rw[eX (by omega),fp (by omega)]
    omega
   have P:(a++u++b).length=a.length+g+b.length:=(by simp only[eK,u,eL]);have e:m+1∈b:=by
    have C:(a++u++b)[p.1]=b[p.1-(a.length+g)]'(by omega):=by
     simp only[eH (show(a++u).length≤p.1 by
      simp only[eK,u,eL];omega),
      eK,u,eL]
    rw[eC] at l;rw[←l,C];exact f4 _
   have hmg:m+1≤g:=(bl e).trans (Nat.le_max_right 1 _);have W:m+1≤p.1:=by omega
   refine⟨2*m+1,?_⟩
   have Q:(2*m+1) % 2≠0:=by omega
   have R:(2*m+1)/2=m:=by omega
   simp only[renewalTransition,Q,↓reduceIte,R,ne_eq,kP,gb,gu,eL,true_and]
   refine⟨W,fa (by rw[jL,gk,eL];omega) fun k U s=>?_,trivial⟩
   simp only[eL] at s;simp only[g4,gh,e6];have s:p.1-(m+1)+k<(a++u++b).length:=by omega
   have C:=h ⟨p.1-(m+1)+k,s⟩;rw[eP,eC] at C;rw[←C];have U:=X (p.1:ℤ) (by omega) (m+1-k) (by omega)
    (by omega);rwa[show(p.1:ℤ)-((m+1-k:ℕ):ℤ)=((p.1-(m+1)+k:ℕ):ℤ) by omega] at U
 have N:IsHereditaryAt dK 0:=by
  intro A _ x F j e d s l;simp only[clampConfig] at e l ⊢;split_ifs at e l with hmem
  · rw[F j e d s l];split_ifs;rfl
  · exact(lt_irrefl 0 e).elim
 have M:en dK:=by
  refine bj o.2.1 fun u v _ _ ⟨x,F,C⟩ ⟨y,H,w⟩=>?_
  refine⟨bk v,fun g P=>?_⟩
  let z:ℤ→ℕ:=fun j=>if j<(u.length:ℤ) then x j else if j<((u.length+g:ℕ):ℤ) then 0
   else if j<((u.length+g+v.length:ℕ):ℤ) then y (j-((u.length+g:ℕ):ℤ))
   else 0
  refine⟨z,fun j e d s l=>?_,fun i=>?_,fun i=>?_⟩
  · dsimp only[z] at e l ⊢;split_ifs at e l with G S h3
    · rw[fp (by omega)];exact F j e d s l
    · exact(lt_irrefl 0 e).elim
    · by_cases O:j-(d:ℤ)<((u.length+g:ℕ):ℤ)
      · have Q:(j-((u.length+g:ℕ):ℤ)).toNat<v.length:=by omega
        have D:=w ⟨(j-((u.length+g:ℕ):ℤ)).toNat,Q⟩
        rw[show(0:ℤ)+(((j-((u.length+g:ℕ):ℤ)).toNat:ℕ):ℤ)= j-((u.length+g:ℕ):ℤ) by omega] at D
        have:y (j-((u.length+g:ℕ):ℤ))≤g:= D▸(bl (j0 v _)).trans P
        rw[eX (by omega),fp O]
      · rw[eX (by omega),eX O,fp (by omega)];have D:=H (j-((u.length+g:ℕ):ℤ)) e d s l
        rwa[show j-((u.length+g:ℕ):ℤ)-(d:ℤ)= j-(d:ℤ)-((u.length+g:ℕ):ℤ) by omega] at D
    · exact(lt_irrefl 0 e).elim
  · simp only[z,eP,show(i.1:ℤ)<(u.length:ℤ) by omega,↓reduceIte];simpa only[eP] using C i
  · have:=i.2
    simp only[z,show ¬(((u.length+g:ℕ):ℤ)+(i.1:ℤ)<(u.length:ℤ)) by omega,
     show ¬(((u.length+g:ℕ):ℤ)+(i.1:ℤ)<((u.length+g:ℕ):ℤ)) by omega,
     show((u.length+g:ℕ):ℤ)+(i.1:ℤ)<((u.length+g+v.length:ℕ):ℤ) by omega,
     ↓reduceIte,l8]
    simpa only[eP] using w i
 have B:∀ n:ℕ,en (dM dO n):=by
  intro n;refine bj (o.2.2.2.2.1 n).2 fun u v _ _ ⟨x,F,C⟩ ⟨y,H,w⟩=>?_
  let K:ℕ:=(dI n).sup fun i=>(dO i).length;refine⟨K,fun g P=>?_⟩
  let z:ℤ→ℕ:=fun j=>if j<(u.length:ℤ) then x j else if j<((u.length+g:ℕ):ℤ) then 0
   else y (j-((u.length+g:ℕ):ℤ))
  refine⟨z,fun i D ⟨j,h⟩=>?_,fun t=>?_,fun t=>?_⟩
  · rcases bm i with⟨c,m,d,_,s⟩;have q:(dO i).length=d+2:=by
     rw[s];simp only[eW,eK,eL,fb]
    have U:d+2≤K:= q▸fG (f:=fun i=>(dO i).length) (eN.mpr D);have Q:z j=c+1:=by
     have:=h ⟨0,by omega⟩
     simp only[eC,s,fQ,gq,eR] at this;exact this
    have R:z (j+((d+1:ℕ):ℤ))=m+1:=by
     have:=h ⟨d+1,by omega⟩
     simp only[eC,s,fX,eL,f7,eH,fO,eR] at this;exact this
    have e:¬((u.length:ℤ)≤j∧j<((u.length+g:ℕ):ℤ)):=by
     rintro⟨O,L⟩;simp only[z,not_lt.mpr O,L,↓reduceIte] at Q;omega
    have l:¬((u.length:ℤ)≤j+((d+1:ℕ):ℤ)∧ j+((d+1:ℕ):ℤ)<((u.length+g:ℕ):ℤ)):=by
     rintro⟨O,L⟩;simp only[z,not_lt.mpr O,L,↓reduceIte] at R;omega
    by_cases T:j<(u.length:ℤ)
    · have O:j+((d+1:ℕ):ℤ)<(u.length:ℤ):=by omega
      exact F i D ⟨j,fun t=>by
       have L:=h t;have J:j+(t.1:ℤ)<(u.length:ℤ):=by have:=t.2;omega
       simpa only[z,J,↓reduceIte] using L⟩
    · have J:((u.length+g:ℕ):ℤ)≤j:=by omega
      exact H i D ⟨j-((u.length+g:ℕ):ℤ),fun t=>by
       have L:=h t;have G:¬(j+(t.1:ℤ)<(u.length:ℤ)):=by omega
       have S:¬(j+(t.1:ℤ)<((u.length+g:ℕ):ℤ)):=by omega
       simp only[z,G,S,↓reduceIte] at L
       rwa[show j-((u.length+g:ℕ):ℤ)+(t.1:ℤ)= j+(t.1:ℤ)-((u.length+g:ℕ):ℤ) by omega]⟩
  · simp only[z,eP,show(t.1:ℤ)<(u.length:ℤ) by omega,↓reduceIte];simpa only[eP] using C t
  · simp only[z,show ¬(((u.length+g:ℕ):ℤ)+(t.1:ℤ)<(u.length:ℤ)) by omega,
     show ¬(((u.length+g:ℕ):ℤ)+(t.1:ℤ)<((u.length+g:ℕ):ℤ)) by omega,
     ↓reduceIte,l8]
    simpa only[eP] using w t
 exact⟨I,Z,Y,E,N,M,B⟩
private abbrev mK:=@renewalShift_presentations_and_mixing
/-- `renewalShift` possesses no uniformly bounded-memory transition presentation (in particular,
it is not a finite-step countable Markov shift). -/
theorem renewalShift_not_bounded_memory : ¬ HasBoundedMemory renewalShift := by
 rintro⟨T,N,M,l,n⟩
 let x:ℤ→ℕ:=fun j=> if j=0 then M+1 else if j=-((M+1:ℕ):ℤ) then 1 else 0
 let y:ℤ→ℕ:=fun j=>if j=0 then M+1 else 0;let z:ℤ→ℕ:=fun j=>if j=-((M+1:ℕ):ℤ) then 1 else 0
 have v:y∈dK:=by
  intro j b d f _;simp only[y] at b ⊢;split_ifs at b with s
  · exact eX (by omega)
  · exact(lt_irrefl 0 b).elim
 have w:z∈dK:=by
  intro j b d f e;simp only[z] at b e ⊢;split_ifs at b e with s
  · exact eX (by omega)
  · exact(lt_irrefl 0 b).elim
 have c:x∈dK:=by
  refine(l.2 x).mpr fun j=>?_
  by_cases s:0≤j
  · rcases(l.2 y).mp v j with⟨i,f,e,h⟩;have u:(T i).1.length≤M:=(l.1 i).2.trans (n _)
    refine⟨i,f,fun t=>?_,?_⟩
    · have b:j-((T i).1.length:ℤ)+(t.1:ℤ)≠-((M+1:ℕ):ℤ):=by omega
      have p:x (j-((T i).1.length:ℤ)+(t.1:ℤ))=y (j-((T i).1.length:ℤ)+(t.1:ℤ)):=by
       simp only[x,y,b,↓reduceIte]
      rw[p];exact e t
    · have b:j≠-((M+1:ℕ):ℤ):=by omega
      simp only[x,y,b,↓reduceIte] at h ⊢;exact h
  · rcases(l.2 z).mp w j with⟨i,f,e,h⟩;refine⟨i,f,fun t=>?_,?_⟩
    · have b:j-((T i).1.length:ℤ)+(t.1:ℤ)≠0:=by have:=t.2;omega
      simp only[x,b,↓reduceIte];exact e t
    · have b:j≠0:=by omega
      simp only[x,b,↓reduceIte];exact h
 have g:=c 0 (by simp only[x,↓reduceIte];omega) (M+1) (by omega) (by simp only[x,↓reduceIte,f7])
 have k:(-((M+1:ℕ):ℤ))≠0:=by omega
 have q:x (-((M+1:ℕ):ℤ))=0:=by simpa only[mo] using g
 have o:x (-((M+1:ℕ):ℤ))=1:=by dsimp only[x];rw[eX k,fp rfl]
 omega
private def bt (M : ℕ) (w : e7 ℕ) : Prop :=
  ∀ i : Fin w.length, w.get i ≤ M ∧
    (0 < w.get i → w.get i ≤ i.1 ∧
      ∀ d : ℕ, 1 ≤ d → d ≤ w.get i → w[i.1 - d]'(by omega) = 0)
private def bu (M : ℕ) : ℕ → fw (e7 ℕ)
  | 0 => {[]}
  | L + 1 =>
    (bu M L).image (fun u => u ++ [0]) ∪
      (dI (min M L)).biUnion fun m =>
        (bu M (L - 1 - m)).image
          (fun u => u ++ dL (m + 1) 0 ++ [m + 1])
private lemma bv {M L : ℕ} {w : e7 ℕ} (h : w ∈ bu M L) : w.length = L := by
 induction L using ii generalizing w with
 | h L ih=>
  cases L with
  | zero=>simp only[bu,j7] at h;simp only[h,fb]
  | succ L=>
   simp only[bu,jZ,ff,j3,eN] at h;rcases h with⟨u,a,rfl⟩|⟨m,b,u,a,rfl⟩
   · simp only[eK,ih L (fE L) a,eW,fb]
   · have c:m<L:=(lt_min_iff.mp b).2;simp only[eK,ih (L-1-m) (by omega) a,eL,eW,fb];omega
private lemma bw (M L : ℕ) (w : e7 ℕ) : w ∈ bu M L ↔ w.length = L ∧ bt M w := by
 induction L using ii generalizing w with
 | h L ih=>
  cases L with
  | zero=>
   simp only[bu,j7,List.length_eq_zero_iff]
   exact⟨fun h=>⟨h,fun i=>by rw[h] at i;exact Fin.elim0 i⟩,fun h=>h.1⟩
  | succ L=>
   refine⟨fun F=>?_,fun⟨b,A⟩=>?_⟩
   · have b:=bv F;refine⟨b,?_⟩
     simp only[bu,jZ,ff,j3,eN] at F;rcases F with⟨u,G,rfl⟩|⟨m,I,u,G,rfl⟩
     · rcases(ih L (fE L) u).mp G with⟨c,n⟩;intro i;rw[eC];by_cases z:i.1<L
       · have a:(u++[0])[i.1]=u[i.1]'(c▸z):= eF (c▸z);rcases n ⟨i.1,c▸z⟩ with⟨s,E⟩;rw[eC] at s E
         refine⟨a▸s,fun l=>?_⟩
         rcases E (a▸l) with⟨y,o⟩
         exact⟨a▸y,fun d g f=>by
          rw[eF (by omega)];exact o d g (a▸f)⟩
       · have x:i.1=L:=(by have:=i.2;simp only[eK,c,eW,fb] at this;omega)
         have a:(u++[0])[i.1]=0:=(by simp only[x,eH c.le,c,fO,eR])
         simp only[a];exact⟨lR M,fun l=>by omega⟩
     · rcases lt_min_iff.mp I with⟨C,H⟩;rcases(ih (L-1-m) (by omega) u).mp G with⟨c,n⟩
       set v:=u++dL (m+1) 0++[m+1];intro i;rw[eC];by_cases s:i.1<u.length
       · have a:v[i.1]=u[i.1]:=(by simp only[v,i6,eF s]);rcases n ⟨i.1,s⟩ with⟨y,o⟩;rw[eC] at y o
         refine⟨a▸y,fun l=>⟨a▸(o (a▸l)).1,fun d g f=>?_⟩⟩
         simp only[v,i6,eF (show i.1-d<u.length by
          omega)]
         exact(o (a▸l)).2 d g (a▸f)
       · by_cases E:i.1<L
         · have a:v[i.1]=0:=by
            simp only[v,eF (show i.1 < (u++dL (m+1) 0).length by
             simp only[eK,c,eL];omega),
             eH (not_lt.mp s),e6]
           exact⟨a▸lR M,fun l=>by omega⟩
         · have x:i.1=L:=by have:=i.2;omega
           have a:v[i.1]=m+1:=by
            have q:(u++dL (m+1) 0).length=L:=(by simp only[eK,c,eL];omega)
            simp only[v,x,eH q.le,q,fO,eR]
           refine⟨by omega,fun _=>⟨by omega,fun d g f=>?_⟩⟩
           have z:d≤m+1:=by omega
           simp only[v,eF (show i.1-d < (u++dL (m+1) 0).length by
            simp only[eK,c,eL];omega),
            eH (show u.length ≤ i.1-d by omega),
            e6]
   · simp only[bu,jZ,ff,j3,eN];have p:=A ⟨L,by omega⟩;rw[eC] at p;cases B:w[L]'(by omega) with
     | zero=>
      left
      refine⟨w.take L,(ih L (fE L) _).mpr ⟨by
       simp only[gk,b];omega,fun i=>?_⟩,?_⟩
      · have x:i.1<L:=(by have:=i.2;simp only[gk,b] at this;omega)
        have a:(w.take L).get i=w.get ⟨i.1,by omega⟩:=(by simp only[eC,gh])
        rcases A ⟨i.1,by omega⟩ with⟨y,o⟩
        exact⟨a▸y,fun l=>⟨a▸(o (a▸l)).1,fun d g f=>by
         rw[gh];exact(o (a▸l)).2 d g (a▸f)⟩⟩
      · refine fa (by simp only[eK,gk,b,eW,fb];omega) fun k x n=>?_
        by_cases D:k<L
        · rw[eF (by simp only[gk,b];omega),gh]
        · have c:k=L:=by omega
          have e:(w.take L).length=L:=by simp only[gk,b];omega
          simp only[c,eH e.le,e,fO,eR,B]
     | succ m=>
      right
      rcases p with⟨C,j⟩;rw[B] at C j;rcases j (iS m) with⟨H,t⟩
      refine⟨m,lt_min_iff.mpr ⟨by omega,by omega⟩,w.take (L-1-m),
       (ih (L-1-m) (by omega) _).mpr ⟨by simp only[gk,b];omega,fun i=>?_⟩,?_⟩
      · have c:i.1<L-1-m:=(by have:=i.2;simp only[gk,b] at this;omega)
        have a:(w.take (L-1-m)).get i=w.get ⟨i.1,by omega⟩:=(by simp only[eC,gh])
        rcases A ⟨i.1,by omega⟩ with⟨y,o⟩
        exact⟨a▸y,fun l=>⟨a▸(o (a▸l)).1,fun d g f=>by
         rw[gh];exact(o (a▸l)).2 d g (a▸f)⟩⟩
      · have e:(w.take (L-1-m)).length=L-1-m:=(by simp only[gk,b];omega)
        refine fa (by simp only[eK,e,eL,eW,fb,b];omega) fun k x n=>?_
        by_cases s:k<L-1-m
        · simp only[i6,eF (e.symm▸s),gh]
        · by_cases E:k<L
          · simp only[eF (show k < (w.take (L-1-m)++dL (m+1) 0).length by
             simp only[eK,e,eL];omega),
             eH (e.symm▸not_lt.mp s),e6]
            have c:=t (L-k) (by omega) (by omega);have a:L-(L-k)=k:=by omega
            simpa only[a] using c.symm
          · have D:k=L:=by omega
            have q:(w.take (L-1-m)++dL (m+1) 0).length=L:=(by simp only[eK,e,eL];omega)
            simp only[D,eH q.le,q,fO,eR,B]
private def bx (a : ℕ → ℝ) (u : e7 ℕ) : ℝ := (u.map a).prod
private lemma bz (a : ℕ → ℝ) (u v : e7 ℕ) : bx a (u ++ v) = bx a u * bx a v := by
 simp only[bx,ig,iw]
private lemma bA {c : ℕ → ℝ} (b : ∀ a, 0 ≤ c a) (u : e7 ℕ) : 0 ≤ bx c u :=
  lI fun r d => by rcases kn.mp d with ⟨a, _, rfl⟩; exact b a
private def bB (a : ℕ → ℝ) (M L : ℕ) : ℝ := ∑ u ∈ bu M L, bx a u
private lemma bC (a : ℕ → ℝ) (M : ℕ) : bB a M 0 = 1 := by simp only[bB,bu,jl,bx,ib,g8]
private lemma bD (d : ℕ → ℝ) (M L : ℕ) : bB d M (L + 1) = d 0 * bB d M L + ∑ m ∈ dI (min M L),
 d 0 ^ (m + 1) * d (m + 1) * bB d M (L - 1 - m) := by
 unfold bB;rw[bu];have c:∀{u v:e7 ℕ}{a b:ℕ},u++[a]=v++[b]→u=v∧a=b:=by
  intro u v a b h
  have:=List.append_inj_right' h rfl
  exact⟨ia h rfl,(List.cons.inj this).1⟩
 have j:Disjoint ((bu M L).image fun u=>u++[0])
   ((dI (min M L)).biUnion fun m=>(bu M (L-1-m)).image fun u=>u++dL (m+1) 0++[m+1]):=by
  rw[lS];intro w f e;simp only[ff,j3,eN] at f e;rcases f with⟨u,_,rfl⟩;rcases e with⟨m,_,v,_,k⟩
  have:=(c k).2;omega
 rw[lN j,ja fun u _ v _ h=>(c h).1]
 have g:iC (↑(dI (min M L))) fun m=> (bu M (L-1-m)).image fun u=>u++dL (m+1) 0++[m+1]:=by
  intro p _ o _ n;change Disjoint _ _;rw[lS];intro w f e;simp only[ff] at f e
  rcases f with⟨u,_,rfl⟩;rcases e with⟨v,_,k⟩;exact n (Nat.succ.inj (c k).2).symm
 rw[jc g];congr 1
 · have e:∀ u:e7 ℕ,bx d (u++[0])=bx d u*d 0:=fun u=>by
    rw[bz];simp[bx]
   simp only[e,←iW];exact kg _ (d 0)
 · refine eS rfl fun m _=>?_
   rw[ja fun u _ v _ h=>ia (c h).1 rfl]
   have l:∀ u:e7 ℕ,bx d (u++dL (m+1) 0++[m+1])=
     d 0^(m+1)*d (m+1)*bx d u:=fun u=>by
    rw[bz,bz];simp only[bx,ld,kT,iv,ib,iO,g8,gv];ring
   simp only[l,←gP]
private lemma bE {c : ℕ → ℝ} (b : ∀ a, 0 ≤ c a) (M L : ℕ) : 0 ≤ bB c M L := fK fun u _ => bA b u
private lemma bF {d : ℕ → ℝ} (b : ∀ a, 0 ≤ d a) (c : 0 < d 0) (M L : ℕ) : 0 < bB d M L := by
 induction L with
 | zero=>rw[bC];exact fr
 | succ L ih=>
  rw[bD];refine add_pos_of_pos_of_nonneg (iL c ih) (fK fun m _=>?_)
  exact fy (fy (iq c.le _) (b _)) (bE b _ _)
private lemma bG (c : ℕ → ℝ) {a b L : ℕ} (h1 : L ≤ a + 1)
 (h2 : L ≤ b + 1) : bB c a L = bB c b L := by
 induction L using ii with
 | h L ih=>
  cases L with
  | zero=>simp only[bC]
  | succ L=>
   rw[bD,bD,kt (by omega:L≤a),kt (by omega:L≤b),ih L (fE L) (by omega) (by omega)]
   congr 1;refine eS rfl fun m hm=>?_
   rw[ih (L-1-m) (by omega) (by omega) (by omega)]
private lemma bH (q : ℝ) (L : ℕ) {M : ℕ} (hM : L ≤ M) :
 bB (fun a => if a = 0 then 1 else q ^ a) M L = if L = 0 then 1 else (1 + q) ^ (L - 1) := by
 let b:ℕ→ℝ:=fun a=>if a=0 then 1 else q^a;change bB b M L=_;induction L using ii with
 | h L ih=>
  match L with
  | 0=>simp only[bC,↓reduceIte]
  | 1=>rw[bD,kt (lR M)];simp only[b,↓reduceIte,bC,gv,kJ,kA,gq,jI,fO,kf]
  | L+2=>
   have d:bB b M (L+2)=bB b M (L+1)+ ∑ m∈dI (L+1),q^(m+1)*bB b M (L-m):=by
    rw[bD,kt (by omega:L+1≤M)];simp only[b,↓reduceIte,g6,one_pow,gb,gK]
   have e:bB b M (L+1)=bB b M L + ∑ m∈dI L,q^(m+1)*bB b M (L-1-m):=by
    rw[bD,kt (by omega:L≤M)];simp only[b,↓reduceIte,g6,one_pow,gb]
   rw[d,Finset.sum_range_succ']
   have c:(∑ k∈dI L,q^(k+1+1)*bB b M (L-(k+1)))=q*∑ k∈dI L,q^(k+1)*bB b M (L-1-k):=by
    rw[Finset.mul_sum];refine eS rfl fun k _=>?_
    rw[show L-(k+1)=L-1-k by omega,hW];ring
   rw[c,show ∑ k∈dI L,q^(k+1)*bB b M (L-1-k)= bB b M (L+1)-bB b M L by linarith only[e]]
   simp only[eP,md,Nat.sub_zero,show bB b M (L+1)+(q*(bB b M (L+1)-bB b M L)+
     q*bB b M L)=(1+q)*bB b M (L+1) by ring]
   rw[ih (L+1) (fE _) (by omega)];simp only[gb,↓reduceIte,gK,←hW];rfl
private lemma bI {b : ℕ → ℝ} (c : ∀ a, 0 ≤ b a) {M : ℕ} {r : ℝ} (j : 0 < r)
 (e : b 0 / r + ∑ m ∈ dI M, b 0 ^ (m + 1) * b (m + 1) / r ^ (m + 2) ≤ 1) (L : ℕ) :
 bB b M L ≤ r ^ L := by
 induction L using ii with
 | h L ih=>
  cases L with
  | zero=>simp only[bC,kf,f7]
  | succ L=>
   rw[bD]
   have d:b 0*bB b M L + ∑ m∈dI (min M L),b 0^(m+1)*b (m+1)*bB b M (L-1-m)≤
     (b 0/r+∑ m∈dI (min M L),b 0^(m+1)*b (m+1)/r^(m+2))*r^(L+1):=by
    rw[mE,iW];refine kK ?_ (e4 fun m n=>?_)
    · rw[jT,gz,←gY,kh _ j.ne'];exact eI (ih L (fE L)) (c 0)
    · have l:m<L:=(lt_min_iff.mp (eN.mp n)).2
      have f:r^(L+1)=r^(L-1-m)*r^(m+2):=(by rw[←pow_add];congr 1;omega)
      have k:b 0^(m+1)*b (m+1)/r^(m+2)*r^(L+1)=b 0^(m+1)*b (m+1)*r^(L-1-m):=by
       rw[f,jT,←gY,kh _ (pow_ne_zero _ j.ne')]
      rw[k];exact eI (ih (L-1-m) (by omega)) (fy (iq (c 0) _) (c _))
   have g:∑ m∈dI (min M L),b 0^(m+1)*b (m+1)/r^(m+2)≤
     ∑ m∈dI M,b 0^(m+1)*b (m+1)/r^(m+2):=
    eQ (Finset.range_mono (lk M L)) fun m _ _=> gx (fy (iq (c 0) _) (c _)) (iq j.le _)
   refine d.trans ?_
   calc
     (b 0/r+∑ m∈dI (min M L),b 0^(m+1)*b (m+1)/r^(m+2))*r^(L+1)
     ≤ 1*r^(L+1):= fJ ((gU g _).trans e) (iq j.le _)
    _ = r^(L+1):=g6 _
private lemma bJ {d : ℕ → ℝ} (k : ∀ a, 0 ≤ d a) (g : 0 < d 0) {M : ℕ} {r : ℝ} (l : 0 < r)
 (f : 1 ≤ d 0 / r + ∑ m ∈ dI M, d 0 ^ (m + 1) * d (m + 1) / r ^ (m + 2)) :
 ∃ b > (0 : ℝ), ∀ L : ℕ, b * r ^ L ≤ bB d M L := by
 let S:fw ℕ:=dI (M+1);have o:S.Nonempty:=⟨0,eN.mpr (iS M)⟩
 let b:ℝ:=(S.image fun j=>bB d M j/r^j).min' (o.image _);have c:0<b:=by
  rw[Finset.lt_min'_iff];intro y e;rcases ff.mp e with⟨j,_,rfl⟩;exact gW (bF k g M j) (i1 l j)
 refine⟨b,c,fun L=>?_⟩
 induction L using ii with
 | h L ih=>
  by_cases s:L<M+1
  · have e:b≤bB d M L/r^L:= Finset.min'_le _ _ (ff.mpr ⟨L,eN.mpr s,rfl⟩);exact(g9 (i1 l L)).mp e
  · obtain⟨K,rfl⟩:∃ K,L=K+1:=⟨L-1,by omega⟩;have e:M≤K:=by omega
    rw[bD,lj e]
    calc
      b*r^(K+1)
      ≤ b*((d 0/r+∑ m∈dI M,d 0^(m+1)*d (m+1)/r^(m+2))*r^(K+1)):=
       eI (by simpa only[g6] using fJ f (iq l.le _)) c.le
     _ = d 0*(b*r^K)+∑ m∈dI M,
        d 0^(m+1)*d (m+1)*(b*r^(K-1-m)):=by
       rw[mE,mul_add,iW,gP];congr 1
       · rw[gz];field_simp[l.ne']
       · refine eS rfl fun m p=>?_
         have q:m<K:=eO (eN.mp p) e
         have n:r^(K+1)=r^(K-1-m)*r^(m+2):=(by rw[←pow_add];congr 1;omega)
         rw[n];have t:=pow_ne_zero (m+2) l.ne';field_simp[t]
     _ ≤ d 0*bB d M K+∑ m∈dI M,
        d 0^(m+1)*d (m+1)*bB d M (K-1-m):=by
       refine kK (eI (ih K (fE K)) g.le) (e4 fun m p=>?_)
       have q:m<K:=eO (eN.mp p) e;exact eI (ih (K-1-m) (by omega)) (fy (iq g.le _) (k _))
private def bK {a : Type*} [Inhabited a] (w : e7 a) (j : ℤ) : a :=
  w.getD (j % (w.length : ℤ)).toNat default
private lemma bL {a : Type*} [Inhabited a] (w : e7 a) (_ : w ≠ []) :
 dP^[w.length] (bK w) = bK w := by
 funext j
 rw[aa];simp only[bK,lc]
private lemma bM {c : Type*} [Inhabited c] (w : e7 c) (k : ℕ)
 (d : k < w.length) : bK w (k : ℤ) = w[k] := by
 have b:0≤(k:ℤ):=eU k;have a:(k:ℤ) % (w.length:ℤ)=(k:ℤ):= fT b (by exact_mod_cast d)
 simp only[bK,a,gc,eD,eG d,eT]
private lemma bN {M L : ℕ} (F : 1 ≤ M) (hL : 2 ≤ L) (u : e7 ℕ) (l : u.length = L - 2) :
 bK ((1 :: u) ++ [0]) ∈ d6 M ↔ bt M u := by
 set w:=(1 ::u)++[0]
 have a:w.length=L:=(by simp only[w,eK,eW,l,fb];omega);have e:(0:ℤ)<(L:ℤ):=by omega
 refine⟨fun⟨D,A⟩ i=>?_,fun t=>⟨fun j B d o h=>?_,fun j=>?_⟩⟩
 · have y:i.1+1<L:=by omega
   have f:bK w ((i.1+1:ℕ):ℤ)=u.get i:=(by rw[bM w (i.1+1) (a.symm▸y),eC];simp only[w,f0,fX,eF i.2])
   refine⟨f▸A _,fun n=>?_⟩
   have x:u.get i ≤ i.1:=by
    by_contra m
    have g:=D ((i.1+1:ℕ):ℤ) (f▸n) (i.1+1) (by omega) (by omega)
    rw[jq,show(0:ℤ)=((0:ℕ):ℤ) from rfl,bM w 0 (by omega)] at g;simp only[w,f0,eR] at g;omega
   refine⟨x,fun d o s=>?_⟩
   have g:=D ((i.1+1:ℕ):ℤ) (f▸n) d o (f▸s);rw[show((i.1+1:ℕ):ℤ)-(d:ℤ)=((i.1+1-d:ℕ):ℤ) by omega,bM w
    (i.1+1-d) (by omega)] at g;have m:i.1+1-d=(i.1-d)+1:=by omega
   simp only[w,m,f0,fX,eF (show i.1-d<u.length by omega)] at g;exact g
 · let r:ℕ:=(j % (L:ℤ)).toNat;have b:r<L:=by have:=fV j e;have:=fi j e.ne';omega
   have y:bK w j=w[r]'(a.symm▸b):=(by simp only[bK,a,r,eD,eG (a.symm▸b),eT])
   rw[y] at B h;by_cases p:r=0
   · have s:w[r]'(a.symm▸b)=1:=(by simp only[w,p,f0,eR]);have f:d=1:=by omega
     have g:(j-1) % (L:ℤ)=(L:ℤ)-1:=by
      have n:j % (L:ℤ)=0:=by have:=fi j e.ne';omega
      rw[iT,n,mo,Int.neg_emod_eq_sub_emod];have m:(1:ℤ) % (L:ℤ)=1:=fT ll (by omega)
      rw[m];exact fT (by omega) (by omega)
     simp only[f,iR,bK,a,g];have m:((L:ℤ)-1).toNat=L-1:=by omega
     have c:(1 ::u).length=L-1:=by simp only[eW,l];omega
     simp only[m,eD,eG (show L-1<w.length by omega),eT,w,eH c.le,c,fO,eR]
   · have v:r<L-1:=by
      by_contra f
      have q:r=L-1:=by omega
      have c:(1 ::u).length=L-1:=by simp only[eW,l];omega
      simp only[w,q,eH c.le,c,fO,eR] at B;omega
     have s:r-1<u.length:=by omega
     have n:w[r]'(a.symm▸b)=u.get ⟨r-1,s⟩:=by
      obtain⟨k,x⟩:∃ k,r=k+1:=⟨r-1,by omega⟩;simp only[x]
      simp only[w,f0,fX,eF (show k<u.length by omega),eC,gK]
     rcases(t ⟨r-1,s⟩).2 (n▸B) with⟨m,z⟩;have E:d ≤ r-1:=h.trans (n▸m)
     have g:(j-(d:ℤ)) % (L:ℤ)=((r-d:ℕ):ℤ):=by
      have f:j % (L:ℤ)=(r:ℤ):=by have:=fi j e.ne';omega
      have:j-(d:ℤ)=(j/(L:ℤ))*(L:ℤ)+((r-d:ℕ):ℤ):=by
       have h:=jU j (L:ℤ);rw[kg] at h;omega
      rw[this,kg,Int.mul_add_emod_self_left,fT (eU _) (by omega)]
     simp only[bK,a,g,gc,eD,eG (show r-d<w.length by omega),eT];have f:r-d=(r-1-d)+1:=by omega
     simp only[w,f,f0,fX,eF (show r-1-d<u.length by omega)];exact z d o (n▸h)
 · let r:ℕ:=(j % (L:ℤ)).toNat;have b:r<L:=by have:=fV j e;have:=fi j e.ne';omega
   simp only[bK,a,eD];by_cases p:r=0
   · have:w[r]'(a.symm▸b)=1:=by simp[w,p]
     simp[show(j % (L:ℤ)).toNat=r from rfl,eG (a.symm▸b),this,F]
   · by_cases v:r<L-1
     · obtain⟨k,x⟩:∃ k,r=k+1:=⟨r-1,by omega⟩;have f:w[r]'(a.symm▸b)=u[k]'(by omega):=by
        simp only[x,w,f0,fX,eF (show k<u.length by omega)]
       simpa[bK,a,show(j % (L:ℤ)).toNat=r from rfl,eD,eG (a.symm▸b),f] using(t ⟨k,by omega⟩).1
     · have q:r=L-1:=by omega
       have c:(1 ::u).length=L-1:=by simp only[eW,l];omega
       have C:w[r]'(a.symm▸b)=0:=(by simp only[w,q];rw[eH c.le];simp[c])
       simp[show(j % (L:ℤ)).toNat=r from rfl,eG (a.symm▸b),C]
private lemma bO {c : ℝ} {j : ℕ → ℝ} (t : ∀ a, 0 ≤ j a) {q : (ℤ → ℕ) → ℝ} (O : ∀ x ∈ dK, ∀ k : ℕ,
 exp (q (dP^[k] x)) = exp c * j (x (k : ℤ))) {L : ℕ} (hL : 1 ≤ L) : dR dK q 1 L = (if L = 1 then 0
 else ofReal (exp ((L : ℝ) * c) * j 1 * j 0 * bB j L (L - 2))) ∧ d7 dK q 1 L = dR dK q 1 L := by
 have z:∀ x∈dK,exp (dH q L x)=exp ((L:ℝ)*c)*bx j (au x 0 L):=by
  intro x y;dsimp only[dH,birkhoffSum];rw[ko]
  have K:(∏ k∈dI L,exp (q (dP^[k] x)))=
    ∏ k∈dI L,(exp c*j (x (k:ℤ))):=
   mF rfl fun k _=>O x y k
  rw[K,prod_mul_distrib,prod_const,f9,←fZ];congr 1
  have f:∀ m:ℕ,(∏ k∈dI m,j (x (k:ℤ)))=bx j (au x 0 m):=by
   intro m;induction m with
   | zero=>simp only[kJ,prod_empty,bx,au,List.ofFn_zero,ib,g8]
   | succ k ih=>
    rw[ky,ih]
    simp only[bx,au,List.ofFn_succ',List.concat_eq_append,ig,iw,eP,Fin.val_castSucc,Fin.val_last,
     iv,ib,iO,g8,gv]
  exact f L
 by_cases K:L=1
 · subst K;have f:d7 dK q 1 1=0:=by
    dsimp only[d7,returnPartition];refine ENNReal.tsum_eq_zero.mpr fun w=>?_
    simp only[lT];intro x y _ o n;have p:x 1=1:=n;have g:=y 1 (by omega) 1 f7 (by omega)
    simp only[iR,jq,o,jI] at g
   have n:dR dK q 1 1=0:=nonpos_iff_eq_zero.mp ((aO dK q 1 Nat.one_pos).trans_eq f)
   simp only[↓reduceIte,n,f,and_self]
 · have Q:2≤L:=by omega
   simp only[K,↓reduceIte];have l:∀ x∈dK,x 0=1→x (L:ℤ)=1 → ∃ u∈bu L (L-2),au x 0 L=(1 ::u)++[0]:=by
    intro x y o D;have s:x ((L-1:ℕ):ℤ)=0:=by
     have g:=y (L:ℤ) (by omega) 1 f7 (by omega);rwa[show(L:ℤ)-((1:ℕ):ℤ)=((L-1:ℕ):ℤ) by omega] at g
    let u:=au x 1 (L-2);have n:u.length=L-2:=av x 1 (L-2);have E:bt L u:=by
     intro i;have p:u.get i=x (1+(i.1:ℤ)):=(by rw[eC,a3]);have f:0<u.get i→u.get i ≤ i.1:=by
      intro v;by_contra B
      have g:=y (1+(i.1:ℤ)) (p▸v) (i.1+1) (by omega) (by omega)
      rw[show(1:ℤ)+(i.1:ℤ)-((i.1+1:ℕ):ℤ)=0 by omega,o] at g;omega
     refine⟨by
          by_cases v:0<u.get i
          · have:=f v;omega
          · omega,fun v=>⟨f v,fun d B F=>?_⟩⟩
     dsimp only[u];rw[a3];have g:=y (1+(i.1:ℤ)) (p▸v) d B (p▸F)
     rwa[show(1:ℤ)+(i.1:ℤ)-(d:ℤ)=1+((i.1-d:ℕ):ℤ) by omega] at g
    refine⟨u,(bw L (L-2) u).mpr ⟨n,E⟩,?_⟩
    have f:(1 ::u).length=L-1:=by simp only[eW,n];omega
    refine fa (by simp only[av,eK,f,eW,fb];omega) fun k v p=>?_
    simp only[au,gs,eP];by_cases F:k=0
    · simp only[F,fQ,o,f0,eR]
    · by_cases G:k<L-1
      · obtain⟨r,I⟩:∃ r,k=r+1:=⟨k-1,by omega⟩;have B:r<u.length:=by omega
        simp only[I,f0,fX];rw[eF B,a3];congr 1;omega
      · have B:k=L-1:=by simp only[av] at v;omega
        simp only[B,s,eH f.le,f,fO,eR]
   let b:{u:e7 ℕ//u∈bu L (L-2)}→
     {x:ℤ→ℕ//x∈dK∧dP^[L] x=x∧x 0=1}:=fun u=>
    let n:u.1.length=L-2:=bv u.2;let w:e7 ℕ:=(1 ::u.1)++[0]
    have B:w.length=L:=(by simp only[w,eK,eW,n,fb];omega)
    have f:=(bN (by omega) Q u.1 n).mpr ((bw L (L-2) u.1).mp u.2).2
    ⟨bK w,f.1,B▸bL w (by
     simp only[w,f0,ne_eq,reduceCtorEq,gu]),by
     have:=bM w 0 (by omega)
     simpa only[fQ,w,f0,eR] using this⟩
   have J:Function.Bijective b:=by
    refine⟨fun f g N=>?_,fun⟨x,y,F,o⟩=>?_⟩
    · have I:(b f).1=(b g).1:=fD Subtype.val N;have s:=bv f.2;have G:=bv g.2;apply f6
      refine fa (s.trans G.symm) fun k v p=>?_
      have E:=jC I ((k+1:ℕ):ℤ);have M:((1 ::f.1)++[0]).length=L:=(by simp only[eK,eW,s,fb];omega)
      have P:((1 ::g.1)++[0]).length=L:=(by simp only[eK,eW,G,fb];omega)
      rw[show(b f).1=bK ((1 ::f.1)++[0]) from rfl,show(b g).1=bK ((1 ::g.1)++[0]) from rfl,
       bM _ (k+1) (by rw[M];omega),
       bM _ (k+1) (by rw[P];omega)] at E
      simpa only[f0,fX,eF v,eF p] using E
    · have D:x (L:ℤ)=1:=(by have:=jC F 0;rw[aa,eP] at this;exact this.trans o)
      rcases l x y o D with⟨u,I,s⟩;refine⟨⟨u,I⟩,f6 ?_⟩
      refine aN (by omega) (b ⟨u,I⟩).2.2.1 F ?_
      rw[s];have n:=bv I;have B:((1 ::u)++[0]).length=L:=(by simp only[eK,eW,n,fb];omega)
      refine fa (by simp only[av,B]) fun k v p=>?_
      simp only[au,gs,eP,b,bM _ k p]
   let e:=Equiv.ofBijective b J
   have C:∀ u:{u:e7 ℕ//u∈bu L (L-2)},exp (dH q L (b u).1)=exp ((L:ℝ)*c)*j 1*j 0*bx j u.1:=by
    intro u;rw[z _ (b u).2.1];have n:=bv u.2
    have B:((1 ::u.1)++[0]).length=L:=(by simp only[eK,eW,n,fb];omega)
    have s:au (b u).1 0 L=(1 ::u.1)++[0]:=
     fa (by simp only[av,B]) fun k v p=>by
      simp only[au,gs,eP,b,bM _ k p]
    rw[s];simp only[bx,f0,iv,ig,ib,iO,iw,g8,gv];ring
   have A:dR dK q 1 L =ofReal (exp ((L:ℝ)*c)*j 1*j 0*bB j L (L-2)):=by
    dsimp only[dR,gurevichPartition];rw[←e.tsum_eq]
    have B:∀ u:{u:e7 ℕ//u∈bu L (L-2)},
      ofReal (exp (dH q L (e u).1))=ofReal (exp ((L:ℝ)*c)*j 1*j 0*bx j u.1):=
     fun u=>fD ofReal (C u)
    simp_rw[B];rw[tsum_fintype,Finset.sum_coe_sort (bu L (L-2)) fun u=>ofReal (exp ((L:ℝ)*c)*j 1*j
     0*bx j u)]
    rw[←fF fun u _=> fy (fy (fy (eE _).le (t 1)) (t 0)) (bA t u),←gP,bB]
   refine⟨A,fB ?_ (aO dK q 1 (by omega))⟩
   have H:d7 dK q 1 L ≤ ∑ u∈bu L (L-2),ofReal (exp ((L:ℝ)*c)*j 1*j 0*bx j u):=by
    let S:fw {w:e7 ℕ//w.length=L}:=
     (bu L (L-2)).attach.image fun u=>
      ⟨(1 ::u.1)++[0],by
       have:=bv u.2
       simp only[eK,eW,this,fb];omega⟩
    let B:{w:e7 ℕ//w.length=L}→ic:=fun w=>
     ⨆ (x:ℤ→ℕ) (_:x∈dK) (_:dX w.1 x 0) (_:x 0=1) (_:x (L:ℤ)=1),ofReal (exp (dH q L x))
    have F:∀ w:{w:e7 ℕ//w.length=L},w∉S→B w=0:=by
     intro w M;simp only[B,lT];intro x y E o D;exfalso;apply M
     rcases l x y o D with⟨u,I,s⟩;have G:w.1=(1 ::u)++[0]:=(by have:=ax E;rwa[w.2,s] at this)
     exact ff.mpr ⟨⟨u,I⟩,mem_attach _ _,f6 G.symm⟩
    change(∑' w,B w)≤_;rw[lm F]
    have G:∀ f∈(bu L (L-2)).attach,∀ g∈(bu L (L-2)).attach,
      (⟨(1 ::f.1)++[0],by
       have:=bv f.2
       simp only[eK,eW,this,fb];omega⟩:
       {w:e7 ℕ//w.length=L})=
      ⟨(1 ::g.1)++[0],by
       have:=bv g.2
       simp only[eK,eW,this,fb];omega⟩→
      f=g:=by
     intro f _ g _ h;have I:(1 ::f.1)++[0]=(1 ::g.1)++[0]:=fD Subtype.val h
     exact f6 (List.cons.inj (ia I rfl)).2
    rw[ja G,←Finset.sum_attach (bu L (L-2))];refine e4 fun u _=>?_
    refine fx fun x=>fx fun y=>fx fun E=> fx fun _=>fx fun _=>?_
    have s:au x 0 L=(1 ::u.1)++[0]:=by
     have n:((1 ::u.1)++[0]).length=L:=(by simp[bv u.2];omega)
     exact fa (by rw[av,n]) fun k v p=>by
      have:=E ⟨k,p⟩
      simp only[a3,eC] at this ⊢;exact this
    rw[z x y,s];refine jD (fD ofReal ?_)
    simp only[bx,f0,iv,ig,ib,iO,iw,g8,gv];ring
   rw[A,bB,gP,fF fun u _=> fy (fy (fy (eE _).le (t 1)) (t 0)) (bA t u)];exact H
/-- Exact periodic and cylinder-return loop counts at the cylinder `[1]` on `renewalShift`:
`0` for `L = 1`, `1` for `L = 2`, and `2 ^ (L - 3)` for every `L ≥ 3`. -/
theorem renewalShift_loop_count :
    gurevichPartition renewalShift 0 1 1 = 0 ∧
      gurevichPartition renewalShift 0 1 2 = 1 ∧
      (∀ L ≥ 3, gurevichPartition renewalShift 0 1 L = (2 : ENNReal) ^ (L - 3)) ∧
      ∀ L ≥ 1, returnPartition renewalShift 0 1 L = gurevichPartition renewalShift 0 1 L := by
 have b:∀ a:ℕ,0≤(if a=0 then (1:ℝ) else (1:ℝ)^a):=fun a=>by
  split_ifs<;>norm_num
 have c:∀ x∈dK,∀ k:ℕ,
   exp ((0:(ℤ→ℕ)→ℝ) (dP^[k] x))=exp 0*(if x (k:ℤ)=0 then 1 else (1:ℝ)^(x (k:ℤ))):=fun _ _ _=>by
  split_ifs<;>simp only[Pi.zero_apply,iI,one_pow,gv]
 refine⟨(bO b c f7).1.trans (by simp only[↓reduceIte]),(bO b c (by omega)).1.trans ?_,
  fun L d=>(bO b c (by omega)).1.trans ?_,
  fun L d=>(bO b c d).2⟩
 · rw[eX (by omega),bH 1 0 (by omega)];norm_num
 · rw[eX (by omega),bH 1 (L-2) (by omega),eX (by omega),eX (by omega:L-2≠0)]
   simp only[kx,iI,show L-2-1=L-3 by omega,one_add_one_eq_two];simp only[↓reduceIte,one_pow,gv,g6]
   rw[k8 ln,ENNReal.ofReal_ofNat]
private lemma bP {c : ℝ} {b : ℕ → ℝ} {a : (ℤ → ℕ) → ℝ} (d : ∀ x ∈ dK, ∀ k : ℕ,
 exp (a (dP^[k] x)) = exp c * b (x (k : ℤ))) {x : ℤ → ℕ} (e : x ∈ dK) (L : ℕ) : exp (dH a L x) =
 exp ((L : ℝ) * c) * bx b (au x 0 L) := by
 dsimp only[dH,birkhoffSum];rw[ko]
 rw[show(∏ k∈dI L,exp (a (dP^[k] x)))= ∏ k∈dI L,(exp c*b (x (k:ℤ))) from mF rfl fun k _=>d x e k,
  prod_mul_distrib,prod_const,f9,←fZ]
 congr 1
 induction L with
 | zero=>simp only[kJ,prod_empty,bx,au,List.ofFn_zero,ib,g8]
 | succ k ih=>
  rw[ky,ih]
  simp only[bx,au,List.ofFn_succ',List.concat_eq_append,ig,
   iw,eP,Fin.val_castSucc,Fin.val_last,iv,ib,
   iO,g8,gv]
private def bQ (M L : ℕ) : fw (e7 ℕ) :=
  {dL L 0} ∪ (dI L).biUnion fun k =>
    (dI M).biUnion fun m =>
      (bu M (L - 1 - k)).image fun u =>
        dL k 0 ++ [m + 1] ++ u
private lemma bR {M L : ℕ} {x : ℤ → ℕ} (q : x ∈ d6 M) : au x 0 L ∈ bQ M L := by
 simp only[bQ,jZ,j7,j3,eN,ff];by_cases e:∀ k<L,x (k:ℤ)=0
 · left
   refine fa (by simp only[av,eL]) fun k b _=>?_
   simp only[av] at b;simp only[au,gs,eP,e k b,e6]
 · right
   have f:∃ k:ℕ,k<L∧x (k:ℤ)≠0:=(by by_contra h;exact e fun k b=>not_not.mp fun p=>h ⟨k,b,p⟩)
   let a:=Nat.find f;rcases mz f with⟨n,m⟩
   have o:∀ k<a,x (k:ℤ)=0:=fun k b=> not_not.mp fun p=>Nat.find_min f b ⟨je b n,p⟩
   have B:x (a:ℤ)≤M:=q.2 (a:ℤ);let u:=au x ((a+1:ℕ):ℤ) (L-1-a);have c:u∈bu M (L-1-a):=by
    refine(bw M (L-1-a) u).mpr ⟨av _ _ _,fun i=>?_⟩
    have b:u.get i=x ((a+1+i.1:ℕ):ℤ):=(by rw[eC,a3];congr 1);refine⟨b▸q.2 _,fun y=>?_⟩
    have t:u.get i ≤ i.1:=by
     by_contra v
     have p:=q.1 ((a+1+i.1:ℕ):ℤ) (b▸y) (i.1+1) (by omega) (by omega)
     rw[show((a+1+i.1:ℕ):ℤ)-((i.1+1:ℕ):ℤ)=(a:ℤ) by omega] at p;exact m p
    refine⟨t,fun d v w=>?_⟩
    dsimp only[u];rw[a3];have p:=q.1 ((a+1+i.1:ℕ):ℤ) (b▸y) d v (b▸w)
    rwa[show((a+1+i.1:ℕ):ℤ)-(d:ℤ)= ((a+1:ℕ):ℤ)+((i.1-d:ℕ):ℤ) by omega] at p
   have l:0<x (a:ℤ):=jg m;refine⟨a,n,x (a:ℤ)-1,by omega,u,c,?_⟩
   have s:u.length=L-1-a:=av _ _ _;refine fa (by simp only[eK,eL,eW,fb,s,av];omega) fun j p b=>?_
   simp only[av] at b;simp only[au,gs,eP];by_cases z:j<a
   · simp only[i6,eF (show j<(dL a 0).length by simp only[eL];exact z),e6,o j z]
   · by_cases A:j=a
     · have b:(dL a 0).length=a:=eL
       have g:(dL a 0++[x (a:ℤ)-1+1]).length=a+1:=(by simp only[eK,b,eW,fb])
       simp only[A,eF (show a<(dL a 0 ++ [x (a:ℤ)-1+1]).length by omega),eH b.le,b,fO,eR];omega
     · have g:(dL a 0++[x (a:ℤ)-1+1]).length=a+1:=(by simp only[eK,eL,eW,fb])
       simp only[eH (show(dL a 0 ++ [x (a:ℤ)-1+1]).length≤j by omega),g,u,au,gs];congr 1;omega
private lemma bS {M L : ℕ} {w : e7 ℕ} (a : w ∈ bQ M L) : w.length = L := by
 simp only[bQ,jZ,j7,j3,eN,ff] at a;rcases a with rfl|⟨k,hk,m,_,u,b,rfl⟩
 · exact eL
 · simp only[eK,eL,eW,fb,bv b];omega
private lemma bT {c : ℝ} {b : ℕ → ℝ} (d : ∀ a, 0 ≤ b a) {E : (ℤ → ℕ) → ℝ} (M : ℕ)
 (F : ∀ x ∈ dK, ∀ k : ℕ, exp (E (dP^[k] x)) = exp c * b (x (k : ℤ))) {r : ℝ} (t : 0 < r)
 (l : b 0 / r + ∑ m ∈ dI M, b 0 ^ (m + 1) * b (m + 1) / r ^ (m + 2) ≤ 1) (L : ℕ) :
 dY (d6 M) E L ≤ ofReal ((1 + (L : ℝ) * ((∑ m ∈ dI M, b (m + 1)) / r)) *
 exp ((L : ℝ) * (c + log r))) := by
 have f:b 0 ≤ r:=by
  have e:0≤∑ m∈dI M,b 0^(m+1)*b (m+1)/r^(m+2):= fK fun m _=> gx (fy (iq (d 0) _) (d _)) (iq t.le _)
  exact(div_le_one t).mp (by linarith only[l,e])
 let S:fw {w:e7 ℕ//w.length=L}:=(bQ M L).attach.image fun w=>⟨w.1,bS w.2⟩
 have p:∀ w:{w:e7 ℕ//w.length=L},w∉S → dU (d6 M) E w.1=0:=by
  intro w H;dsimp only[dU,wordWeight];simp only[lT];intro x C s;exfalso;apply H
  have e:au x 0 L=w.1:=(by have:=ax s;rw[w.2] at this;exact this.symm);have y:w.1∈bQ M L:=e▸bR C
  exact ff.mpr ⟨⟨w.1,y⟩,mem_attach _ _,rfl⟩
 dsimp only[dY,wordPartition];rw[lm p]
 have D:∀ o∈(bQ M L).attach,∀ j∈(bQ M L).attach,(⟨o.1,bS o.2⟩:{w:e7 ℕ//w.length=L})=
   ⟨j.1,bS j.2⟩→ o=j:=
  fun _ _ _ _ h=>f6 (fD (fun z:{w:e7 ℕ//w.length=L}=>z.1) h)
 rw[ja D];have q:∀ w:{w:e7 ℕ//w∈bQ M L},dU (d6 M) E w.1 ≤ ofReal (exp ((L:ℝ)*c)*bx b w.1):=by
  intro w;dsimp only[dU,wordWeight];refine fx fun x=>fx fun C=>fx fun s=>?_
  have y:=bS w.2
  have e:au x 0 L=w.1:=(by have:=ax s;rw[y] at this;exact this.symm);rw[y,bP F C.1 L,e]
 refine(e4 fun w _=>q w).trans ?_
 rw[mq (bQ M L) (fun w=>ofReal (exp ((L:ℝ)*c)*bx b w)),←fF fun w _=> fy (eE _).le (bA d w),←gP]
 refine eM ?_
 have n:∑ w∈bQ M L,bx b w ≤ (1+(L:ℝ)*((∑ m∈dI M,b (m+1))/r))*r^L:=by
  unfold bQ
  have e:∀ A B:fw (e7 ℕ),
    ∑ w∈A∪B,bx b w≤(∑ w∈A,bx b w)+∑ w∈B,bx b w:=
   fun A B=>by
    rw[←k3];exact le_add_of_nonneg_right (fK fun _ _=>bA d _)
  refine(e _ _).trans ?_
  have J:∑ w∈({dL L 0}:fw (e7 ℕ)),bx b w ≤ r^L:=(by simp only[jl,bx,ld,kT];exact hG (d 0) f L)
  have K:∑ w∈(dI L).biUnion (fun k=>(dI M).biUnion fun m=>
    (bu M (L-1-k)).image fun u=>dL k 0++[m+1]++u),
    bx b w≤(L:ℝ)*((∑ m∈dI M,b (m+1))/r)*r^L:=by
   have y:∀(I:fw ℕ) (G:ℕ→fw (e7 ℕ)),∑ w∈I.biUnion G,bx b w≤∑ i∈I,∑ w∈G i,bx b w:=by
    intro I G;induction I using Finset.induction_on with
    | empty=>simp
    | @insert i S hni ih=>rw[Finset.biUnion_insert,mr hni];exact(e _ _).trans (gU ih _)
   refine iF ((y _ _).trans (e4 (g:=fun _=>∑ m∈dI M,(b (m+1)/r)*r^L) fun k H=>?_)) ?_
   · refine(y _ _).trans (e4 (g:=fun m=>(b (m+1)/r)*r^L) fun m _=>?_)
     refine(sum_image_le_of_nonneg fun _ _=>bA d _).trans ?_
     have C:∀ u:e7 ℕ,bx b (dL k 0++[m+1]++u)=
       b 0^k*b (m+1)*bx b u:=fun u=>by
      rw[bz,bz];simp only[bx,ld,kT,iv,ib,iO,g8,gv]
     simp only[C,←gP];have N:k<L:=eN.mp H
     have s:r^L=r^k*r*r^(L-1-k):=(by rw[gY,←hW,←pow_add];congr 1;omega)
     calc
       b 0^k*b (m+1)*bB b M (L-1-k)
       ≤ r^k*b (m+1)*r^(L-1-k):=
        mG (fJ (hG (d 0) f k) (d _)) (bI d t l _) (bE d _ _) (fy (iq t.le k) (d _))
      _ =(b (m+1)/r)*r^L:=by
        rw[s,jT];field_simp[t.ne']
   · simp only[←iW,←lz,f5,f9,fo,i3];exact f7
  linarith only[J,K,mE (1:ℝ) ((L:ℝ)*((∑ m∈dI M,b (m+1))/r)) (r^L)]
 have v:exp ((L:ℝ)*(c+log r))=exp ((L:ℝ)*c)*r^L:=(by rw[mul_add,fN,fZ (log r),iz t])
 rw[v,←gY,kg _ (exp ((L:ℝ)*c)),gY];exact eI n (eE _).le
private lemma bU {x : fW} {a : ℝ} (h : ∀ b > (0 : ℝ), x ≤ ((a + b : ℝ) : fW)) : x ≤ (a : fW) := by
 cases x using EReal.rec with
 | bot=>exact ke
 | top=>exfalso;exact not_top_lt (gE (h 1 fr) (iJ _))
 | coe y=>rw[fI];exact gV fun b c=>fI.mp (h b c)
private lemma bV {c : ℝ} {b : ℕ → ℝ} (f : ∀ a, 0 < b a) {p : (ℤ → ℕ) → ℝ} {M : ℕ} (S : 1 ≤ M)
 (D : ∀ x ∈ dK, ∀ k : ℕ, exp (p (dP^[k] x)) = exp c * b (x (k : ℤ))) {r : ℝ} (B : 0 < r)
 (o : b 0 / r + ∑ m ∈ dI M, b 0 ^ (m + 1) * b (m + 1) / r ^ (m + 2) = 1) :
 dT (d6 M) p = ((c + log r : ℝ) : fW) ∧ dN (d6 M) p = ((c + log r : ℝ) : fW) := by
 have j:∀ a,0≤b a:=fun a=>(f a).le;have E:dT (d6 M) p≤((c+log r:ℝ):fW):=by
  refine bU fun d g=>?_
  let K:ℝ:=(∑ m∈dI M,b (m+1))/r;have A:0≤K:=gx (fK fun m _=>j _) B.le;let C:ℝ:=1+K/d
  have y:0<C:=add_pos_of_pos_of_nonneg fr (gx A g.le);refine aE y (L₀:=0) fun L _=>?_
  refine(bT j M D B o.le L).trans (eM ?_)
  have q:1+(L:ℝ)*d≤exp ((L:ℝ)*d):=(by linarith only[Real.add_one_le_exp ((L:ℝ)*d)])
  have G:(L:ℝ)*K=(K/d)*((L:ℝ)*d):=by field_simp[g.ne']
  have H:C*(1+(L:ℝ)*d)=1+K/d+(L:ℝ)*d+(L:ℝ)*K:=(by simp only[C];rw[G];ring)
  have F:0≤K/d+(L:ℝ)*d:= ms (gx A g.le) (fy (eU L) g.le)
  have h:1+(L:ℝ)*K≤C*exp ((L:ℝ)*d):=
   (by linarith only[H,F]:1+(L:ℝ)*K≤C*(1+(L:ℝ)*d)).trans (eI q y.le)
  calc
    (1+(L:ℝ)*K)*exp ((L:ℝ)*(c+log r))
    ≤ C*exp ((L:ℝ)*d)*exp ((L:ℝ)*(c+log r)):= fJ h (eE _).le
   _ = C*exp ((L:ℝ)*(c+log r+d)):=by rw[gY,←fN];congr 2;ring
 rcases bJ j (f 0) B o.ge with⟨l,v,P⟩;have z:0<l*b 1*b 0/r^2:= gW (iL (iL v (f 1)) (f 0)) (i1 B 2)
 have n:((c+log r:ℝ):fW)≤d4 (d6 M) p 1:=by
  refine aG z (L₀:=2) fun L T=>?_
  let d:{u:e7 ℕ//u∈bu M (L-2)}→
    {x:ℤ→ℕ//x∈d6 M∧dP^[L] x=x∧x 0=1}:=fun u=>
   let q:=bv u.2;let w:e7 ℕ:=(1 ::u.1)++[0];have A:w.length=L:=(by simp only[w,eK,eW,q,fb];omega)
   ⟨bK w,(bN S T u.1 q).mpr ((bw _ _ _).mp u.2).2,A▸bL w (by simp only[w,f0,ne_eq,reduceCtorEq,gu]),
    by
     simpa only[fQ,w,f0,eR] using
     bM w 0 (by omega)⟩
  have F:gJ d:=by
   intro h g Q;have J:(d h).1=(d g).1:=fD Subtype.val Q;have G:=bv h.2;have H:=bv g.2
   apply f6;refine fa (G.trans H.symm) fun k O y=>?_
   have R:=jC J ((k+1:ℕ):ℤ);have I:((1 ::h.1)++[0]).length=L:=(by simp only[eK,eW,G,fb];omega)
   have N:((1 ::g.1)++[0]).length=L:=(by simp only[eK,eW,H,fb];omega)
   rw[show(d h).1=bK ((1 ::h.1)++[0]) from rfl,show(d g).1=bK ((1 ::g.1)++[0]) from rfl,
    bM _ (k+1) (by rw[I];omega),
    bM _ (k+1) (by rw[N];omega)] at R
   simpa only[f0,fX,eF O,eF y] using R
  have g:=fe F (fun x:{x:ℤ→ℕ//x∈d6 M∧dP^[L] x=x∧x 0=1}=> ofReal (exp (dH p L x.1)));refine iF ?_ g
  have I:∀ u:{u:e7 ℕ//u∈bu M (L-2)},
    ofReal (exp (dH p L (d u).1))=ofReal (exp ((L:ℝ)*c)*b 1*b 0*bx b u.1):=by
   intro u;congr 1
   rw[bP D (d u).2.1.1 L];have q:=bv u.2
   have A:((1 ::u.1)++[0]).length=L:=(by simp only[eK,eW,q,fb];omega)
   have h:au (d u).1 0 L=(1 ::u.1)++[0]:=
    fa (by simp only[av,A]) fun k _ y=>by
     simp only[au,gs,eP,d,bM _ k y]
   rw[h];simp only[bx,f0,iv,ig,ib,iO,iw,g8,gv];ring
  simp_rw[I];rw[tsum_fintype,Finset.sum_coe_sort (bu M (L-2)) fun u=>ofReal (exp ((L:ℝ)*c)*b 1*b
   0*bx b u)]
  rw[←fF fun u _=> fy (fy (fy (eE _).le (f 1).le) (f 0).le) (bA j u),←gP,←bB]
  · refine eM ?_
    have q:r^L=r^(L-2)*r^2:=by rw[←pow_add];congr 1;omega
    rw[mul_add,fN,fZ (x:=log r),iz B,q]
    have h:(l*b 1*b 0/r^2)*(exp ((L:ℝ)*c)*(r^(L-2)*r^2))=exp ((L:ℝ)*c)*b 1*b 0*(l*r^(L-2)):=by
     field_simp[B.ne']
    rw[h];exact eI (P (L-2)) (fy (fy (eE _).le (f 1).le) (f 0).le)
 have s:((c+log r:ℝ):fW)≤dN (d6 M) p:= n.trans (k4 (d4 (d6 M) p) 1);have t:=aS (d6 M) p
 exact⟨fB E (s.trans t),fB (t.trans E) s⟩
private lemma bW {q : ℝ} (d : 0 < q) {M : ℕ} (F : 1 ≤ M) :
 ∃! r : ℝ, 0 < r ∧ 1 / r + ∑ m ∈ dI M, q ^ (m + 1) / r ^ (m + 2) = 1 := by
 let f:ℝ→ℝ:=fun r=>1/r+∑ m∈dI M,q^(m+1)/r^(m+2);have c:∀ ⦃a b:ℝ⦄,0<a→a<b→f b<f a:=by
  intro a b g e
  refine add_lt_add (one_div_lt_one_div_of_lt g e) (sum_lt_sum (fun m _=>?_)
   ⟨0,eN.mpr F,i8 (i1 d 1) (i1 g 2) (pow_lt_pow_left₀ e g.le (by omega))⟩)
  exact(i8 (i1 d _) (i1 g _) (pow_lt_pow_left₀ e g.le (by omega))).le
 have C:1<f 1:=by
  simp only[f,div_one,one_pow,lt_add_iff_pos_right];exact k5 (fun m _=>i1 d _) ⟨0,eN.mpr F⟩
 have n:f (1+q)<1:=by
  have j:q/(1+q)<1:=(div_lt_one (by linarith only[d])).mpr (by linarith only[d])
  have G:0≤q/(1+q):=gx d.le (by linarith only[d])
  have t:∑ m∈dI M,q^(m+1)/(1+q)^(m+2)=(1/(1+q))*((q/(1+q))*∑ m∈dI M,(q/(1+q))^m):=by
   rw[gP,gP];refine eS rfl fun m _=>?_
   have h:1+q≠0:=by linarith only[d]
   rw[div_pow,gz (1+q) (m+1),gz (1+q) m,gz q m];field_simp[h]
  have k:∑ m∈dI M,(q/(1+q))^m =(1-(q/(1+q))^M)/(1-q/(1+q)):=by
   rw[geom_sum_eq j.ne,←neg_div_neg_eq];congr 1<;>ring
  have e:0<(q/(1+q))^M:=i1 (gW d (by linarith only[d])) M
  have g:∑ m∈dI M,(q/(1+q))^m<1/(1-q/(1+q)):=by
   rw[k];exact div_lt_div_of_pos_right (by linarith only[e]) (by linarith only[j])
  have z:(1/(1+q))*((q/(1+q))*(1/(1-q/(1+q))))=q/(1+q):=by
   have h:(1+q)≠0:=by linarith only[d]
   have u:1-q/(1+q)=1/(1+q):=by field_simp[h];ring
   rw[u];field_simp[h]
  have v:f (1+q)<1/(1+q)+q/(1+q):=by
   have h:0<1+q:=by linarith only[d]
   have u:f (1+q)<1/(1+q)+ (1/(1+q))*((q/(1+q))*(1/(1-q/(1+q)))):=by
    dsimp only[f];rw[t];exact add_lt_add_right (mul_lt_mul_of_pos_left
     (mul_lt_mul_of_pos_left g (gW d h)) (one_div_pos.mpr h)) _
   rwa[z] at u
  rwa[←k2,mA (by linarith only[d])] at v
 have o:ContinuousOn f (Set.Icc 1 (1+q)):=by
  refine ContinuousOn.add (iG.div continuousOn_id fun x e=>by linarith[e.1])
   (continuousOn_finsetSum _ fun m _=> iG.div (continuousOn_id.pow _) fun x e=>
     pow_ne_zero _ (by linarith[e.1]))
 have p:(1:ℝ)∈Set.Icc (f (1+q)) (f 1):=⟨n.le,C.le⟩
 rcases intermediate_value_Icc' (by linarith only[d]) o p with⟨r,w,l⟩
 refine⟨r,⟨by linarith only[w.1],l⟩,fun s ⟨B,y⟩=>?_⟩
 rcases lt_trichotomy s r with A|E|D
 · linarith only[c B A,l,y]
 · exact E
 · linarith only[c (by linarith only[w.1]) D,l,y]
private lemma bX {q : ℝ} (z : 0 < q) {r : ℕ → ℝ}
 (F : ∀ M ≥ 1, 0 < r M ∧ 1 / r M + ∑ m ∈ dI M, q ^ (m + 1) / (r M) ^ (m + 2) = 1) :
 (∀ M ≥ 1, 1 < r M ∧ r M < 1 + q ∧ r M < r (M + 1)) ∧ Tendsto r gf (nhds (1 + q)) := by
 let f:ℕ→ℝ→ℝ:=fun M x=>1/x+∑ m∈dI M,q^(m+1)/x^(m+2);have d:∀ M≥1,∀ ⦃a b:ℝ⦄,0<a→a<b→f M b<f M a:=by
  intro M w a b p k
  refine add_lt_add (one_div_lt_one_div_of_lt p k) (sum_lt_sum (fun m _=> (i8 (i1 z _) (i1 p _)
    (pow_lt_pow_left₀ k p.le (by omega))).le)
   ⟨0,eN.mpr w,i8 (i1 z 1) (i1 p 2) (pow_lt_pow_left₀ k p.le (by omega))⟩)
 have C:∀ M≥1,f M (1+q)=1-(q/(1+q))^(M+1):=by
  intro M _;have o:(1+q)≠0:=by linarith only[z]
  have k:q/(1+q)≠1:=(by intro h;have:=(div_eq_one_iff_eq o).mp h;linarith only[this])
  have n:∑ m∈dI M,q^(m+1)/(1+q)^(m+2)=(q/(1+q)^2)*∑ m∈dI M,(q/(1+q))^m:=by
   rw[gP];refine eS rfl fun m _=>?_
   rw[div_pow,show m+2=m+1+1 by omega,gz,gz,gz];field_simp[o]
  simp only[f];rw[n,geom_sum_eq k];have O:q/(1+q)-1=-(1/(1+q)):=by field_simp[o];ring
  rw[O,hW,div_pow,div_pow];field_simp[o];ring
 have j:∀ M≥1,1 < r M∧r M<1+q∧r M < r (M+1):=by
  intro M w;rcases F M w with⟨G,y⟩;have O:1 < r M:=by
   by_contra p
   have B:1<f M 1:=by
    simp only[f,div_one,one_pow,lt_add_iff_pos_right];exact k5 (fun m _=>i1 z _) ⟨0,eN.mpr w⟩
   rcases eq_or_lt_of_le (not_lt.mp p) with E|k
   · dsimp only[f] at B;rw[E] at y;linarith only[B,y]
   · linarith only[d M w G k,B,y]
  have U:r M<1+q:=by
   by_contra E
   have B:f M (1+q)<1:=by
    rw[C M w]
    have:0<(q/(1+q))^(M+1):=i1 (gW z (by linarith only[z])) _
    linarith only[this]
   rcases eq_or_lt_of_le (not_lt.mp E) with H|k
   · rw[H] at B;linarith only[B,y]
   · linarith only[d M w (by linarith only[z]) k,B,y]
  have V:r M < r (M+1):=by
   rcases F (M+1) (by omega) with⟨J,E⟩;have K:1<f (M+1) (r M):=by
    have B:f (M+1) (r M)=f M (r M)+q^(M+1)/(r M)^(M+2):=(by simp only[f,gF,li])
    rw[B];dsimp only[f];rw[y];linarith only[gW (i1 z (M+1)) (i1 G (M+2))]
   by_contra p
   rcases eq_or_lt_of_le (not_lt.mp p) with H|k
   · rw[←H] at K;linarith only[K,E]
   · linarith only[d (M+1) (by omega) J k,K,E]
  exact⟨O,U,V⟩
 refine⟨j,Metric.tendsto_atTop.mpr fun T I=>?_⟩
 let s:ℝ:=max 1 (1+q-T/2);have L:s<1+q:=max_lt (by linarith only[z]) (by linarith only[I])
 have c:0<s:=eO fr (fm _ _);by_cases P:s≤q
 · obtain⟨l,v⟩:=exists_nat_gt s;refine⟨max 1 (l+1),fun M w=>?_⟩
   have e:1≤M:=(fm _ _).trans w;have u:1<f M s:=by
    have n:(M:ℝ)/s≤∑ m∈dI M,q^(m+1)/s^(m+2):=by
     have y:∀ m∈dI M,1/s≤q^(m+1)/s^(m+2):=fun m _=>by
      rw[gz s (m+1),←div_div];refine e9 ?_ c.le
      exact(one_le_div (i1 c _)).mpr (hG c.le P _)
     calc
      (M:ℝ)/s=∑ _∈dI M,(1/s):=by
        simp only[f5,f9,fo,mul_one_div]
      _ ≤ _:=e4 y
    have y:1<(M:ℝ)/s:=(one_lt_div c).mpr (by
     have:l+1≤M:=(fg _ _).trans w
     exact v.trans (by exact_mod_cast (by omega:l<M)))
    simp only[f];linarith only[n,y,one_div_pos.mpr c]
   have N:s < r M:=by
    by_contra p
    rcases eq_or_lt_of_le (not_lt.mp p) with H|k
    · rw[←H] at u;linarith only[u,(F M e).2]
    · linarith only[d M e (F M e).1 k,u,(F M e).2]
   rw[kp,abs_of_neg (by linarith only[(j M e).2.1])]
   have:1+q-T/2≤s:=fg _ _
   linarith only[N,this,I]
 · have g:q<s:=not_le.mp P;have A:0<q/s:=gW z c;have t:q/s<1:=(div_lt_one c).mpr g
   have S:1<1/(s-q):=(one_lt_div (by linarith only[g])).mpr (by linarith only[L])
   have Q:0<(s-q)*(1/(s-q)-1)*(s/q):= iL (iL (by linarith only[g]) (by linarith only[S])) (gW c z)
   rcases exists_pow_lt_of_lt_one Q t with⟨l,v⟩;refine⟨max 1 l,fun M w=>?_⟩
   have e:1≤M:=(fm _ _).trans w
   have R:(q/s)^M<(s-q)*(1/(s-q)-1)*(s/q):= gE (lV A.le t.le ((fg _ _).trans w)) v
   have D:f M s=(1-(q/s)^(M+1))/(s-q):=by
    have o:s≠0:=c.ne';have y:s-q≠0:=by linarith only[g]
    have n:∑ m∈dI M,q^(m+1)/s^(m+2)=(q/s^2)*∑ m∈dI M,(q/s)^m:=by
     rw[gP];refine eS rfl fun m _=>?_
     rw[div_pow,show m+2=m+1+1 by omega,gz,gz,gz];field_simp[o]
    simp only[f];rw[n,geom_sum_eq t.ne];have O:q/s-1=-((s-q)/s):=by field_simp[o];ring
    rw[O,hW,div_pow,div_pow];field_simp[o,y];ring
   have u:1<f M s:=by
    rw[D,one_lt_div (by linarith only[g]),gz];have E:=mul_lt_mul_of_pos_right R A
    have B:(s-q)*(1/(s-q)-1)*(s/q)*(q/s)=1-(s-q):=by
     have y:s-q≠0:=by linarith only[g]
     field_simp[c.ne',z.ne',y]
    linarith only[E,B]
   have N:s < r M:=by
    by_contra p
    rcases eq_or_lt_of_le (not_lt.mp p) with H|k
    · rw[←H] at u;linarith only[u,(F M e).2]
    · linarith only[d M e (F M e).1 k,u,(F M e).2]
   rw[kp,abs_of_neg (by linarith only[(j M e).2.1])]
   have:1+q-T/2≤s:=fg _ _
   linarith only[N,this,I]
/-- Exact `(M + 1)`-nacci topological and Gurevich entropies of the finite-alphabet truncations
`renewalTrunc M` (`M ≥ 1`), strictly increasing to `Real.log 2`. -/
theorem renewalShift_knacci_lower_entropy :
    ∃ lam : ℕ → ℝ,
      (∀ M ≥ 1, 1 < lam M ∧ lam M < 2 ∧
        (lam M) ^ (M + 1) = ∑ j ∈ range (M + 1), (lam M) ^ j ∧
        lam M < lam (M + 1) ∧
        topPressure (renewalTrunc M) 0 = ((Real.log (lam M) : ℝ) : EReal) ∧
        gurevichPressure (renewalTrunc M) 0 = ((Real.log (lam M) : ℝ) : EReal)) ∧
      Tendsto (fun M : ℕ => Real.log (lam M)) atTop (nhds (Real.log 2)) := by
 have u:∀ M:ℕ,∃ r:ℝ,1≤M →
   0 < r∧1/r+∑ m∈dI M,(1:ℝ)^(m+1)/r^(m+2)=1:=fun M=>by
  by_cases q:1≤M
  · rcases bW fr q with⟨r,b,_⟩;exact⟨r,fun _=>b⟩
  · exact⟨1,fun h=>(q h).elim⟩
 choose lam hlam using u
 rcases bX fr hlam with⟨d,n⟩;have s:∀ a:ℕ,0<(1:ℝ):=fun _=>fr
 have t:∀ x∈dK,∀ k:ℕ,
   exp ((0:(ℤ→ℕ)→ℝ) (dP^[k] x))=exp 0*1:=fun _ _ _=>by
  simp only[Pi.zero_apply,iI,gv]
 refine⟨lam,fun M q=>?_,?_⟩
 · rcases d M q with⟨w,y,C⟩;have o:0<lam M:=fr.trans w;have b:=(hlam M q).2
   have e:(1:ℝ)/lam M + ∑ m∈dI M,(1:ℝ)^(m+1)*1/(lam M)^(m+2)=1:=(by simpa only[gv] using b)
   rcases bV s q t o e with⟨l,g⟩;simp only[eP] at l g
   have p:(lam M)^(M+1)=∑ j∈dI (M+1),(lam M)^j:=by
    have f:=fD (fun z=>z*(lam M)^(M+1)) b;simp only[g6,mE,iW,one_pow] at f
    rw[←f,kC,add_comm (∑ _∈dI M,_)];congr 1
    · rw[ku,gz,kh _ o.ne']
    · rw[←Finset.sum_range_reflect (fun k=>lam M^k) M];refine eS rfl fun m A=>?_
      have B:m<M:=eN.mp A;have c:(lam M)^(M+1)=(lam M)^(M-1-m)*(lam
       M)^(m+2):=(by rw[←pow_add];congr 1;omega);rw[c,ku,kh _ (pow_ne_zero _ o.ne')]
   exact⟨w,by linarith only[y],p,C,l,g⟩
 · have v:Tendsto lam gf (nhds 2):=by simpa only[one_add_one_eq_two] using n
   exact(lE (by norm_num)).tendsto.comp v
private lemma bY {c : ℝ} {q : ℝ} (S : 0 < q) (I : q ≤ 1)
    {d : (ℤ → ℕ) → ℝ}
    (Q : ∀ x ∈ dK, ∀ k : ℕ,
      exp (d (dP^[k] x)) =
        exp c * (if x (k : ℤ) = 0 then 1 else q ^ (x (k : ℤ))))
    {T : ℕ → e7 ℕ × ℕ} {N : ℕ → ℕ} (hT : ea dK T N) :
    let p : fW := ((c + log (1 + q) : ℝ) : fW)
    (⨆ n : ℕ, dT (dQ T n) d) = p ∧
      (⨆ n : ℕ, dN (dQ T n) d) = p ∧
      Tendsto (fun n : ℕ => dT (dQ T n) d) gf (nhds p) ∧
      Tendsto (fun n : ℕ => dN (dQ T n) d) gf (nhds p) ∧
      dN dK d = p ∧
      d4 dK d 1 = p := by
 let t:ℕ→ℝ:=fun a=>if a=0 then 1 else q^a
 have G:∀ a,0<t a:=fun a=>by dsimp only[t];split_ifs;exacts [fr,i1 S a]
 have o:0<1+q:=by linarith only[S]
 have u:∀ M:ℕ,t 0/(1+q)+∑ m∈dI M,t 0^(m+1)*t (m+1)/(1+q)^(m+2)≤1:=by
  intro M;by_cases v:M=0
  · subst v;simp only[t,↓reduceIte,kJ,kA,gq];exact(div_le_one o).mpr (by linarith only[S])
  · have e:(1+q)≠0:=o.ne'
    have P:q/(1+q)≠1:=fun h=>by
     have:=(div_eq_one_iff_eq e).mp h;linarith only[this]
    simp only[t,↓reduceIte,one_pow,g6,gb]
    have w:∑ m∈dI M,q^(m+1)/(1+q)^(m+2)=(q/(1+q)^2)*∑ m∈dI M,(q/(1+q))^m:=by
     rw[gP];refine eS rfl fun m _=>?_
     rw[div_pow,show m+2=m+1+1 by omega,gz,gz,gz];field_simp[e]
    rw[w,geom_sum_eq P];have X:q/(1+q)-1=-(1/(1+q)):=by field_simp[e];ring
    have R:1/(1+q)+ q/(1+q)^2*(((q/(1+q))^M-1)/ -(1/(1+q)))=1-(q/(1+q))^(M+1):=by
     rw[hW,div_pow,div_pow];field_simp[e];ring
    rw[X,R];linarith only[iq (gx S.le o.le) (M+1)]
 have bq:∀ M:ℕ,∃ r:ℝ,1≤M →
   0 < r∧1/r+∑ m∈dI M,q^(m+1)/r^(m+2)=1:=fun M=>by
  by_cases v:1≤M
  · rcases bW S v with⟨r,hr,_⟩;exact⟨r,fun _=>hr⟩
  · exact⟨1,fun h=>(v h).elim⟩
 choose r hr using bq
 rcases bX S hr with⟨_,aq⟩
 have O:Tendsto (fun M:ℕ=>((c+log (r M):ℝ):fW)) gf
   (nhds ((c+log (1+q):ℝ):fW)):=
  kR.continuousAt.tendsto.comp (ft.add ((lE o.ne').tendsto.comp aq))
 have y:∀ M:ℕ,∃ n:ℕ,d6 M⊆dQ T n:=fun M=>
  aT hT (fun _ h=>h.1) (dI (M+1)) fun _ h j=>eN.mpr (i7 (h.2 j))
 have D:∀ n:ℕ,∃ M:ℕ,dQ T n⊆d6 M:=fun n=>by
  refine⟨(dI n).sup fun i=>(T i).2,fun x R=>
   ⟨(hT.2 x).mpr fun j=>let ⟨i,_,hm⟩:=R j;⟨i,hm⟩,fun j=>?_⟩⟩
  rcases R j with⟨i,Y, -, -,e⟩;exact e▸fG (f:=fun i=>(T i).2) (eN.mpr Y)
 have B:∀ M:ℕ,dT (d6 M) d≤((c+log (1+q):ℝ):fW):=by
  intro M;refine bU fun e w=>?_
  let K:ℝ:=(∑ m∈dI M,t (m+1))/(1+q);have hK:0≤K:=gx (fK fun m _=>(G _).le) o.le;let C:ℝ:=1+K/e
  have hC:0<C:=add_pos_of_pos_of_nonneg fr (gx hK w.le);refine aE hC (L₀:=0) fun L _=>?_
  refine(bT (fun a=>(G a).le) M Q o (u M) L).trans (eM ?_)
  have W:1+(L:ℝ)*e≤exp ((L:ℝ)*e):=(by linarith only[Real.add_one_le_exp ((L:ℝ)*e)])
  have X:(L:ℝ)*K=(K/e)*((L:ℝ)*e):=by field_simp[w.ne']
  have h2:C*(1+(L:ℝ)*e)=1+K/e+(L:ℝ)*e+(L:ℝ)*K:=(by simp only[C];rw[X];ring)
  have h3:0≤K/e+(L:ℝ)*e:= ms (gx hK w.le) (fy (eU L) w.le)
  have P:1+(L:ℝ)*K≤C*exp ((L:ℝ)*e):=
   (by linarith only[h2,h3]:1+(L:ℝ)*K≤C*(1+(L:ℝ)*e)).trans (eI W hC.le)
  calc
    (1+(L:ℝ)*K)*exp ((L:ℝ)*(c+log (1+q)))
    ≤ C*exp ((L:ℝ)*e)*exp ((L:ℝ)*(c+log (1+q))):= fJ P (eE _).le
   _ = C*exp ((L:ℝ)*(c+log (1+q)+e)):=by rw[gY,←fN];congr 2;ring
 have l:((c+log (1+q):ℝ):fW)≤ ⨆ n:ℕ,dN (dQ T n) d:=by
  refine le_of_tendsto O ((eV 1).mono fun M v=>?_)
  rcases y M with⟨n,W⟩;have P:t 0/r M + ∑ m∈dI M,t 0^(m+1)*t (m+1)/(r M)^(m+2)=1:=by
   simpa only[t,↓reduceIte,one_pow,g6,gb] using(hr M v).2
  rw[←(bV G v Q (hr M v).1 P).2];exact il n (aM W d)
 have g:(⨆ n:ℕ,dT (dQ T n) d)≤
   ((c+log (1+q):ℝ):fW):=
  fx fun n=>let ⟨M,v⟩:=D n;(aJ v d).trans (B M)
 have s:(⨆ n:ℕ,dN (dQ T n) d)≤
   ⨆ n:ℕ,dT (dQ T n) d:=
  kN fun n=>aS _ d
 have Z:(⨆ n:ℕ,dT (dQ T n) d)=((c+log (1+q):ℝ):fW):= fB g (l.trans s)
 have an:(⨆ n:ℕ,dN (dQ T n) d)=
   ((c+log (1+q):ℝ):fW):=
  fB (s.trans g) l
 have E:mv (fun n=>dT (dQ T n) d):=fun m n V=>
  aJ (show dQ T m⊆dQ T n from fun _ R j=> let ⟨i,Y,hm⟩:=R j;⟨i,eO Y V,hm⟩) d
 have F:mv (fun n=>dN (dQ T n) d):=fun m n V=>
  aM (show dQ T m⊆dQ T n from fun _ R j=> let ⟨i,Y,hm⟩:=R j;⟨i,eO Y V,hm⟩) d
 have A:∀{L:ℕ},1≤L→∀ x∈dK,dP^[L] x=x→x∈d6 L:=by
  intro L W x R P;refine⟨R,fun j=>?_⟩
  by_contra Y
  have hz:=R j (by omega) L W (by omega);have v:=jC P (j-(L:ℤ));rw[aa,mm] at v;omega
 have J:(∀ a,t a≤1)→ dN dK d≤((c+log (1+q):ℝ):fW):=by
  intro Y;refine fx fun a=>bU fun e w=>?_
  let C:ℝ:=1+1/((1+q)*e^2)*2;have hC:0<C:=by positivity
  refine aE hC (L₀:=1) fun L W=>?_
  have X:dR dK d a L≤dY (d6 L) d L:=by
   calc
     dR dK d a L
     ≤ dR (d6 L) d a L:=by
      let P:{x:ℤ→ℕ//x∈dK∧dP^[L] x=x∧x 0=a}→
        {x:ℤ→ℕ//x∈d6 L∧dP^[L] x=x∧x 0=a}:=
       fun x=>⟨x.1,A (by omega) x.1 x.2.1 x.2.2.1,x.2.2⟩
      have v:gJ P:=fun _ _ h=> f6 (fD (fun z=>z.1) h);exact fe v (fun x=>ofReal (exp (dH d L x.1)))
    _ ≤ d7 (d6 L) d a L:=
      aO _ d a (by omega)
    _ ≤ dY (d6 L) d L:=aP _ d a L
  refine X.trans ((bT (fun b=>(G b).le) L Q o (u L) L).trans (eM ?_))
  have P:∑ m∈dI L,t (m+1)≤(L:ℝ):=(e4 fun m _=>Y _).trans (by simp only[f5,f9,fo,gv,f7])
  have X:((L:ℝ)*e)^2/2≤exp ((L:ℝ)*e):=by
   have R:0≤(L:ℝ)*e:=fy (eU L) w.le;have v:=kQ R 3;simp only[kC,Finset.range_zero,Finset.sum_empty,
    kf,Nat.factorial,iR,div_one,eP,md] at v;linarith only[v,R]
  have R:1+(L:ℝ)*((∑ m∈dI L,t (m+1))/(1+q))≤ C*exp ((L:ℝ)*e):=by
   have hA:(L:ℝ)*((∑ m∈dI L,t (m+1))/(1+q))≤ (L:ℝ)^2/(1+q):=by rw[sq,i3];exact eI (e9 P o.le) (eU L)
   have hB:(L:ℝ)^2/(1+q)=(1/((1+q)*e^2)*2)*(((L:ℝ)*e)^2/2):=(by field_simp[o.ne',w.ne'])
   have cw:(1:ℝ)≤exp ((L:ℝ)*e):= Real.one_le_exp (fy (eU L) w.le)
   have v:0≤1/((1+q)*e^2)*2:=by positivity
   calc
     1+(L:ℝ)*((∑ m∈dI L,t (m+1))/(1+q))
     ≤ 1+(1/((1+q)*e^2)*2)*(((L:ℝ)*e)^2/2):=by linarith only[hA,hB]
    _ ≤ exp ((L:ℝ)*e)+
      (1/((1+q)*e^2)*2)*exp ((L:ℝ)*e):=
      kK cw (eI X v)
    _ = C*exp ((L:ℝ)*e):=by simp only[C];ring
  calc
    (1+(L:ℝ)*((∑ m∈dI L,t (m+1))/(1+q)))* exp ((L:ℝ)*(c+log (1+q)))
    ≤ C*exp ((L:ℝ)*e)*exp ((L:ℝ)*(c+log (1+q))):= fJ R (eE _).le
   _ = C*exp ((L:ℝ)*(c+log (1+q)+e)):=by rw[gY,←fN];congr 2;ring
 have U:d4 dK d 1=((c+log (1+q):ℝ):fW):=by
  have v:0<q/(1+q)^3:=gW S (i1 o 3)
  have e:∀ L≥3,dR dK d 1 L =ofReal ((q/(1+q)^3)* exp ((L:ℝ)*(c+log (1+q)))):=by
   intro L W;rw[(bO (fun a=>(G a).le) Q (by omega)).1,eX (by omega),bH q (L-2) (by omega),eX
    (by omega)];congr 1
   have w:(1+q)^L=(1+q)^(L-3)*(1+q)^3:=(by rw[←pow_add];congr 1;omega)
   simp only[t,jI,↓reduceIte,md,gv,show L-2-1=L-3 by omega,mul_add,fN,fZ,iz o,w];field_simp[o.ne']
  exact fB (aE v (L₀:=3) fun L W=>(e L W).le) (aG v (L₀:=3) fun L W=>(e L W).ge)
 have H:q≤1→dN dK d=((c+log (1+q):ℝ):fW):=
  fun I=>fB (J fun a=>by dsimp only[t];split_ifs;exacts [f7,kX S.le I]) (U▸k4 (d4 dK d) 1)
 exact⟨Z,an,Z▸iY E,an▸iY F,H I,U⟩
private lemma bZ (F : ℕ → e7 ℕ) (n : ℕ) : ∃ M : ℕ, ∀ i < n, ∀ a ∈ F i, a ≤ M :=
  ⟨(dI n).sup fun k => bk (F k), fun _ b _ c =>
    (bl c).trans (fG (f := fun i => bk (F i)) (eN.mpr b))⟩
private lemma b0 {F : ℕ → e7 ℕ} (k : ei dK F) {n M b : ℕ}
 (m : ∀ i < n, ∀ a ∈ F i, a ≤ M) (hb : M < b) : bK [0, b] ∈ dM F n := by
 intro i l ⟨j,hoc⟩;have q:F i≠[]:=k.1 i;have e:∀ t:Fin (F i).length,(F i).get t=0:=by
  intro t;have p:(F i).get t≤M:=m i l _ (j0 (F i) t);have d:=hoc t;have c:([0,b]:e7 ℕ).length=2:=rfl
  have f:(j+(t.1:ℤ)) % 2=0∨(j+(t.1:ℤ)) % 2=1:=by omega
  rcases f with h|h
  · simp[bK,c,h] at d;exact d.symm
  · have g:b=(F i).get t:=by simpa[bK,c,h] using d
    have o:=m i l b (g.symm▸j0 (F i) t);omega
 exact(k.2 (fun _=>0)).mp br i ⟨0,fun t=>(e t).symm⟩
private lemma b1 {F : ℕ → e7 ℕ} (E : ei dK F) {e : ℕ → ℝ}
 (z : ¬ Summable (fun a : ℕ => exp (e a))) (n : ℕ) : d4 (dM F n) (dS e) 0 = ⊤ ∧
 dN (dM F n) (dS e) = ⊤ := by
 rcases bZ F n with⟨M,C⟩;have g:∀ L≥2,dR (dM F n) (dS e) 0 L=⊤:=by
  intro L hL
  let d:{k:ℕ//M<k}→
    {x:ℤ→ℕ//x∈dM F n∧dP^[L] x=x∧x 0=0}:=fun k=>
   let w:e7 ℕ:=dL (L-1) 0++[k.1];have f:w.length=L:=(by simp only[w,eK,eL,eW,fb];omega)
   have s:bK w∈dM F n:=by
    intro i B ⟨j,hoc⟩;have p:∀ t:Fin (F i).length,(F i).get t=0:=by
     intro t;have G:(F i).get t≤M:=C i B _ (j0 (F i) t);have o:=hoc t;have y:(0:ℤ)<(L:ℤ):=by omega
     let r:=((j+(t.1:ℤ)) % (L:ℤ)).toNat;have u:r<L:=by
      have:=fV (j+(t.1:ℤ)) y
      have:=fi (j+(t.1:ℤ)) y.ne';omega
     have m:w[r]'(f.symm▸u)=(F i).get t:=by
      have q:w.getD r default=(F i).get t:=(by simpa only[bK,f] using o)
      rwa[eD,eG (f.symm▸u),eT] at q
     dsimp only[w] at m;have l:(dL (L-1) 0).length=L-1:=eL;by_cases c:r<L-1
     · rw[eF (l.symm▸c),e6] at m;exact m.symm
     · have A:r=L-1:=by omega
       simp only[A,eH l.le,l,fO,eR] at m;have D:=C i B _ (m▸j0 (F i) t);have:=k.2;omega
    exact(E.2 (fun _=>0)).mp br i ⟨0,fun t=>(p t).symm⟩
   ⟨bK w,s,f▸bL w (fd (by omega)),by
     have l:=bM w 0 (by omega)
     simpa only[fQ,w,eF (show 0<(dL (L-1) 0).length by
       simp only[eL];omega),e6] using l⟩
  have p:gJ d:=by
   intro l m y;have q:=jC (fD Subtype.val y) ((L-1:ℕ):ℤ);have c:(dL (L-1) 0).length=L-1:=eL
   have f:∀ b:ℕ,(dL (L-1) 0++[b]).length=L:=fun b=>by
    simp only[eK,c,eW,fb];omega
   have s:(dL (L-1) 0++[l.1]).length=L:=by simp;omega
   have u:(dL (L-1) 0++[m.1]).length=L:=by simp;omega
   rw[show(d l).1=bK (dL (L-1) 0++[l.1]) from rfl,show(d m).1=bK (dL (L-1) 0++[m.1]) from rfl,
    bM _ (L-1) (by rw[s];omega),
    bM _ (L-1) (by rw[u];omega),
    eH c.le,eH c.le] at q
   simp only[c,fO,ip] at q;exact f6 q
  have q:=fe p (fun x=>ofReal (exp (dH (dS e) L x.1)))
  have o:∀ k:{k:ℕ//M<k},dH (dS e) L (d k).1 =((L-1:ℕ):ℝ)*e 0+e k.1:=by
   intro k;dsimp only[dH,birkhoffSum]
   have l:∑ i∈dI L,dS e (dP^[i] (d k).1)=
     (∑ i∈dI (L-1),dS e (dP^[i] (d k).1))+ dS e (dP^[L-1] (d k).1):=by
    rw[show dI L=dI ((L-1)+1) from fD dI (by omega),gF]
   rw[l];have c:(dL (L-1) 0).length=L-1:=eL
   have f:(dL (L-1) 0++[k.1]).length=L:=(by simp only[eK,c,eW,fb];omega);congr 1
   · have s:∀ j∈dI (L-1),
       dS e (dP^[j] (d k).1)=e 0:=fun j u=>by
      have m:j<L-1:=eN.mp u
      simp only[oneSymbolPotential,aa,eP,d,bM _ j (by rw[f];omega),eF (c.symm▸m),e6]
     rw[eS rfl s,f5,f9,fo]
   · simp only[oneSymbolPotential,aa,eP,d];rw[bM _ (L-1) (by rw[f];omega)]
     simp only[eH c.le,c,fO,eR]
  have f:(∑' k:{k:ℕ//M<k},ofReal (exp (e k.1)))=⊤:=by
   by_contra s
   have c:Summable (fun j:ℕ=>exp (e (j+(M+1)))):=by
    let u:ℕ→{k:ℕ//M<k}:=fun j=>⟨j+(M+1),by omega⟩
    have l:gJ u:=fun _ _ h=>by
     have:=fD Subtype.val h;dsimp only[u] at this;omega
    have m:(∑' j:ℕ,ofReal (exp (e (j+(M+1)))))≠⊤:= fR s (fe l (fun k=>ofReal (exp (e k.1))))
    have y:=lh m;simpa only[fk (eE _).le] using y
   exact z ((fU (M+1)).mp c)
  refine top_unique (iF ?_ q)
  have c:∀ k:{k:ℕ//M<k},
    ofReal (exp (dH (dS e) L (d k).1))=
     ofReal (exp (((L-1:ℕ):ℝ)*e 0))* ofReal (exp (e k.1)):=fun k=>by
   rw[o k,fN,fl (eE _).le]
  simp_rw[c];rw[f2,f,ENNReal.mul_top (io.mpr (eE _)).ne']
 have v:d4 (dM F n) (dS e) 0=⊤:= aH ((eV 2).mono g).frequently
 exact⟨v,top_unique (v▸k4 (d4 (dM F n) _) 0)⟩
/-- Presentation-independent topological entropy disproof on `renewalShift`: across every valid
forbidden-word list `F` and transition list `(T, N)`, the lower topological and Gurevich entropies
converge to `Real.log 2` (the intrinsic Gurevich entropy of `renewalShift`), whereas every upper
shift `upperShift F n` has infinite Gurevich entropy `⊤`. -/
theorem renewalShift_entropy_disproof {F : ℕ → List ℕ} {T : ℕ → List ℕ × ℕ} {N : ℕ → ℕ}
    (hF : IsForbiddenPresentation renewalShift F)
    (hT : IsTransitionPresentation renewalShift T N) :
    Tendsto (fun n : ℕ => topPressure (lowerShift T n) 0) atTop
        (nhds ((Real.log 2 : ℝ) : EReal)) ∧
      Tendsto (fun n : ℕ => gurevichPressure (lowerShift T n) 0) atTop
        (nhds ((Real.log 2 : ℝ) : EReal)) ∧
      gurevichPressure renewalShift 0 = ((Real.log 2 : ℝ) : EReal) ∧
      (∀ n : ℕ, gurevichPressure (upperShift F n) 0 = ⊤) ∧
      (⨆ n : ℕ, topPressure (lowerShift T n) 0) ≠
        (⨅ n : ℕ, gurevichPressure (upperShift F n) 0) := by
 have e:∀ x∈dK,∀ k:ℕ,
   exp ((0:(ℤ→ℕ)→ℝ) (dP^[k] x))=exp 0*(if x (k:ℤ)=0 then 1 else (1:ℝ)^(x (k:ℤ))):=fun _ _ _=>by
  split_ifs<;>simp only[Pi.zero_apply,iI,one_pow,gv]
 have a:=bY fr f7 e hT;simp only[eP,one_add_one_eq_two] at a
 have c:∀ n:ℕ,dN (dM F n) 0=⊤:=fun n=>by
  have d:¬ Summable (fun _:ℕ=>exp (0:ℝ)):=by
   simp only[iI];exact fun h=>jI (tendsto_nhds_unique ft h.tendsto_atTop_zero)
  have b:(0:(ℤ→ℕ)→ℝ)=dS (fun _=>0):=rfl;rw[b];exact(b1 hF d n).2
 refine⟨a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,c,?_⟩
 rw[a.1,show(⨅ n:ℕ,dN (dM F n) 0)=⊤ by
  simp only[c,iInf_const]]
 exact(iJ _).ne
private lemma b2 (c a B : ℝ) (x : ℤ → ℕ) : dV c a B x = c + dV 0 a B x := by
 dsimp only[dV,diagPotential];split_ifs<;>ring
private lemma b3 (c e B : ℝ) {x : ℤ → ℕ} (g : x ∈ dK) (k : ℕ) : exp (dV c e B (dP^[k] x)) =
 exp c * (if x (k : ℤ) = 0 then 1 else (exp (-e)) ^ (x (k : ℤ))) := by
 dsimp only[dV,diagPotential];simp only[aa,eP];by_cases d:x (k:ℤ)=0
 · simp only[d,↓reduceIte,gv]
 · have a:x (-1+(k:ℤ))≠x (k:ℤ):=by
    have b:=g (k:ℤ) (by omega) 1 f7 (by omega);have f:(k:ℤ)-(1:ℤ)=-1+(k:ℤ):=by omega
    simp only[iR] at b;rw[←f,b];omega
   simp only[d,a,↓reduceIte,←fZ];rw[←fN];congr 1;ring
private lemma b4 {γ : ℝ} (c : 0 < γ) : Summable (fun m : ℕ => exp (-((m + 1 : ℕ) : ℝ) * γ)) ∧
 (∑' m : ℕ, exp (-((m + 1 : ℕ) : ℝ) * γ)) = exp (-γ) / (1 - exp (-γ)) := by
 have b:0≤exp (-γ):=(eE _).le;have a:exp (-γ)<1:=gO.mpr (by linarith only[c])
 have d:∀ m:ℕ,exp (-((m+1:ℕ):ℝ)*γ)=
   exp (-γ)*(exp (-γ))^m:=fun m=>by
  rw[←hW,←fZ];congr 1;push_cast;ring
 simp_rw[d];exact⟨(iX b a).mul_left _,by rw[tsum_mul_left,j8 b a,←div_eq_mul_inv]⟩
private lemma b5 {a : ℝ} (d : 0 < a) (M : ℕ) : (∑' m : ℕ, exp (-((M + 1 + m : ℕ) : ℝ) * a)) =
 exp (-((M + 1 : ℕ) : ℝ) * a) / (1 - exp (-a)) := by
 have c:0≤exp (-a):=(eE _).le;have b:exp (-a)<1:=gO.mpr (by linarith only[d])
 have e:∀ m:ℕ,exp (-((M+1+m:ℕ):ℝ)*a)=
   exp (-((M+1:ℕ):ℝ)*a)*(exp (-a))^m:=fun m=>by
  rw[←fZ,←fN];congr 1;push_cast;ring
 simp_rw[e];rw[tsum_mul_left,j8 c b,←div_eq_mul_inv]
private def b6 (c d B : ℝ) (b a : ℕ) : ℝ :=
  if a = 0 then c else if b = a then c + B else c - (a : ℝ) * d
private lemma b7 (c a B : ℝ) (x : ℤ → ℕ) (k : ℕ) :
 dV c a B (dP^[k + 1] x) = b6 c a B (x (k : ℤ)) (x ((k + 1 : ℕ) : ℤ)) := by
 simp only[diagPotential,b6,aa,eP,show(-1:ℤ)+((k+1:ℕ):ℤ)=(k:ℤ) by omega]
private def b8 (M : ℕ) : lP (ℤ → ℕ) :=
  {x : ℤ → ℕ | ∀ j : ℤ, 1 ≤ x j → x j ≤ M →
    ∀ d : ℕ, 1 ≤ d → d ≤ x j →
      (∀ r : ℕ, 1 ≤ r → r < d → x (j - (r : ℤ)) = 0) →
      x (j - (d : ℤ)) = 0 ∨ M < x (j - (d : ℤ))}
private def b9 (M k b : ℕ) : ℕ := if b = 0 then min M (k + 1) else if b ≤ M then 0 else M
private def ca (M : ℕ) : e7 ℕ → ℕ
  | [] => M
  | a :: rest => rest.foldl (b9 M) (if 1 ≤ a ∧ a ≤ M then 0 else M)
private lemma cb (M : ℕ) {u : e7 ℕ} (c : u ≠ []) (b : ℕ) : ca M (u ++ [b]) = b9 M (ca M u) b := by
 cases u with
 | nil=>exact absurd rfl c
 | cons a rest=>
   simp only[ca,f0,List.foldl_append,List.foldl_cons,
   mg]
private lemma cc (M : ℕ) (u : e7 ℕ) : ca M u ≤ M := by
 cases u with
 | nil=>exact f7
 | cons a rest=>
  suffices ∀ init≤M,rest.foldl (b9 M) init≤M from this _ (by split_ifs<;>omega)
  induction rest with
  | nil=>intro init h;exact h
  | cons b tl ih=>
   intro init _;refine ih _ ?_
   unfold b9;split_ifs<;>omega
private lemma cd {M : ℕ} {u : e7 ℕ} (h : u ≠ []) {c : ℕ}
 (d : u.getLast h = c) (j : 1 ≤ c) (g : c ≤ M) : ca M u = 0 := by
 cases u with
 | nil=>exact absurd rfl h
 | cons a rest=>
  cases rest with
  | nil=>simp only[List.getLast_singleton] at d;subst d;simp only[ca,mg,j,g,and_self,↓reduceIte]
  | cons b tl=>
   have f:(a ::(b ::tl).dropLast)≠[]:=jM _ _;have e:a ::b ::tl=(a ::(b ::tl).dropLast)++[c]:=by
    rw[f0,←d];exact fD (a ::·) (jy (jM b tl)).symm
   rw[e,cb M f c];simp only[b9,show c≠0 by omega,g,↓reduceIte]
private lemma ce {M : ℕ} {x : ℤ → ℕ} :
    ∀ t : ℕ, 1 ≤ t → ca M (au x 0 t) < M →
      let k := ca M (au x 0 t)
      k < t ∧ 1 ≤ x (((t - 1 - k : ℕ) : ℤ)) ∧ x (((t - 1 - k : ℕ) : ℤ)) ≤ M ∧
        ∀ r : ℕ, 1 ≤ r → r ≤ k → x (((t - r : ℕ) : ℤ)) = 0 := by
 intro t ht;induction t with
 | zero=>omega
 | succ t ih=>
  cases t with
  | zero=>
   have b:au x 0 1=[x 0]:=by simp[au]
   rw[b];simp only[ca,mg];split_ifs with h
   · intro _;exact⟨Nat.one_pos,h.1,h.2,fun _ l f=>by omega⟩
   · intro a;exact absurd a (lt_irrefl M)
  | succ s=>
   have g:au x 0 (s+1+1)=au x 0 (s+1)++[x ((s+1:ℕ):ℤ)]:=(by rw[a4 x 0 (s+1) 1];congr 1;simp[au])
   have j:au x 0 (s+1)≠[]:= fd (by rw[av];omega);rw[g,cb M j];unfold b9;split_ifs with hb0 hbM
   · intro a;have e:ca M (au x 0 (s+1))<M:=by omega
     have d:min M (ca M (au x 0 (s+1))+1)=ca M (au x 0 (s+1))+1:=kt (by omega);rw[d]
     rcases ih (by omega) e with⟨l,f,p,m⟩;refine⟨by omega,?_,?_,fun r o n=>?_⟩
     · convert f using 2;omega
     · convert p using 2;omega
     · by_cases b:r=1
       · subst b;simpa only[gK] using hb0
       · have c:=m (r-1) (by omega) (by omega)
         convert c using 2;omega
   · intro _;simp only[gK,Nat.sub_zero];exact⟨by omega,by omega,hbM,fun _ l f=>by omega⟩
   · intro a;exact absurd a (lt_irrefl M)
private lemma cf {M : ℕ} {x : ℤ → ℕ} (o : x ∈ b8 M) {t : ℕ} (n : 1 ≤ t)
 (j : 1 ≤ x (t : ℤ)) (f : x (t : ℤ) ≤ M) : x (t : ℤ) ≤ ca M (au x 0 t) := by
 by_contra d
 have a:ca M (au x 0 t)<x (t:ℤ):=Nat.lt_of_not_ge d;let k:=ca M (au x 0 t)
 rcases ce (x:=x) t n (eO a f) with⟨q,p,m,h⟩
 have c:=o (t:ℤ) j f (k+1) (by omega) (by omega) fun r e l=>by
  rw[show(t:ℤ)-(r:ℤ)=((t-r:ℕ):ℤ) by omega];exact h r e (by omega)
 rw[show(t:ℤ)-((k+1:ℕ):ℤ)=((t-1-k:ℕ):ℤ) by omega] at c
 have b:x ((t-1-k:ℕ):ℤ)=x ((t-1-ca M (au x 0 t):ℕ):ℤ):=rfl;rw[b] at c;rcases c with h0|g
 · omega
 · omega
private noncomputable def cg (M : ℕ) (q V : ℝ) (a k : ℕ) : ℝ :=
  if M < a then V else (1 - q ^ (k + 1)) / (1 - q)
private lemma ch (M : ℕ) {q V : ℝ} (b : 0 ≤ q) (a : q < 1) (d : 1 ≤ V)
 (c k : ℕ) : 1 ≤ cg M q V c k := by
 unfold cg;split_ifs
 · exact d
 · rw[one_le_div (by linarith only[a])]
   have:q^(k+1)≤q:=by
    rw[gz];exact jf b (kX b a.le)
   linarith only[this]
private lemma ci (M : ℕ) {q V : ℝ} (c : 0 ≤ q) (b : q < 1) (a k : ℕ) :
 cg M q V a k ≤ max (1 / (1 - q)) V := by
 unfold cg;split_ifs
 · exact fg _ _
 · refine(e9 ?_ (by linarith only[b])).trans (fm _ _)
   linarith only[iq c (k+1)]
private lemma cj {M a : ℕ} {h B d V : ℝ} (n : 0 < h) (e : 0 < V) (s : exp B < d)
 (o : 2 * (1 + exp (-h)) / ((1 - exp (-h)) * (d - exp B)) ≤ V)
 (p : exp (-((M + 1 : ℕ) : ℝ) * h) / (1 - exp (-h)) ≤ (d - exp B) / 2)
 {f : ℕ → ℝ} (c : Summable (fun m : ℕ => f (M + 1 + m))) (k : ∀ m : ℕ, f (M + 1 + m) =
 (if a = M + 1 + m then exp B else exp (-((M + 1 + m : ℕ) : ℝ) * h)) * V)
 (j : ∑ b ∈ dI (M + 1), f b ≤ (1 + exp (-h)) / (1 - exp (-h))) :
 (∑ b ∈ dI (M + 1), f b) + (∑' m : ℕ, f (M + 1 + m)) ≤ d * V := by
 let q:=exp (-h);have z:q<1:=gO.mpr (by linarith only[n]);have x:0<1-q:=by linarith only[z]
 have t:Summable (fun m:ℕ=>exp (-((M+1+m:ℕ):ℝ)*h)):=
  ((fU M).mpr (b4 n).1).congr fun m=>by
   congr 1;push_cast;ring
 have u:=(hasSum_ite_eq (a-(M+1)) (exp B)).summable
 have A:∀ m,f (M+1+m)≤(exp (-((M+1+m:ℕ):ℝ)*h)+ if m=a-(M+1) then exp B else 0)*V:=fun m=>by
  rw[k];refine fJ ?_ e.le
  by_cases C:a=M+1+m
  · rw[fp C,fp (show m=a-(M+1) by omega)];linarith only[(eE (-((M+1+m:ℕ):ℝ)*h)).le]
  · rw[eX C];split_ifs with hm
    · linarith only[(eE B).le]
    · linarith only
 have g:(∑' m:ℕ,f (M+1+m))≤ (exp B+exp (-((M+1:ℕ):ℝ)*h)/(1-q))*V:=by
  refine(c.tsum_le_tsum A ((t.add u).mul_right V)).trans (jD ?_)
  rw[tsum_mul_right,t.tsum_add u,b5 n M,tsum_ite_eq,add_comm]
 have l:0<d-exp B:=by linarith only[s]
 have v:=eI o (gx l.le ln)
 have y:(d-exp B)/2*(2*(1+q)/((1-q)*(d-exp B)))=(1+q)/(1-q):=by field_simp[l.ne',x.ne']
 have w:=fJ (add_le_add_left p (exp B)) e.le;change(∑ b∈dI (M+1),f b)≤(1+q)/(1-q) at j
 linarith only[j,g,v,y,w]
private lemma ck {M k : ℕ} {c a V : ℝ} (s : 0 < c) (A : 1 ≤ V) (o : 1 + exp (-c) < a)
 (l : exp (-((M + 1 : ℕ) : ℝ) * c) / (1 - exp (-c)) ≤ (a - (1 + exp (-c))) / V)
 (B : k ≤ M) {f : ℕ → ℝ} (p : f 0 ≤ (1 - exp (-c) ^ (k + 2)) / (1 - exp (-c)))
 (z : ∀ m ∈ dI M, f (m + 1) = if m < k then exp (-c) ^ (m + 1) else 0)
 (e : ∀ m : ℕ, f (M + 1 + m) = exp (-((M + 1 + m : ℕ) : ℝ) * c) * V) :
 (∑ b ∈ dI (M + 1), f b) + (∑' m : ℕ, f (M + 1 + m)) ≤
 a * ((1 - exp (-c) ^ (k + 1)) / (1 - exp (-c))) := by
 let q:=exp (-c);have h:0<q:=eE _;have g:q<1:=gO.mpr (by linarith only[s])
 have y:0<1-q:=by linarith only[g]
 have j:0<V:=eO fr A;have n:∑ b∈dI (M+1),f b≤(1+q)*((1-q^(k+1))/(1-q)):=by
  rw[k6,eS rfl z,←lO,show(dI M).filter (fun m=>m<k)=dI k from by
    ext m;simp only[eJ,eN];omega]
  have w:(∑ m∈dI k,q^(m+1))=q*(1-q^k)/(1-q):=by
   have t:(∑ m∈dI k,q^(m+1))=q*∑ m∈dI k,q^m:=(by rw[gP];exact eS rfl fun m _=>hW q m)
   rw[t,geom_sum_eq g.ne,show(q^k-1)/(q-1)=(1-q^k)/(1-q) by
    rw[div_eq_div_iff (sub_ne_zero.mpr g.ne) (sub_ne_zero.mpr g.ne.symm)];ring,
    i3]
  rw[w]
  have t:(1-q^(k+2))/(1-q)+q*(1-q^k)/(1-q)=(1+q)*((1-q^(k+1))/(1-q)):=(by rw[←k2,←i3];congr 1;ring)
  change f 0≤(1-q^(k+2))/(1-q) at p;linarith only[p,t]
 have d:(∑' m:ℕ,f (M+1+m))=(exp (-((M+1:ℕ):ℝ)*c)/(1-q))*V:=(by simp_rw[e];rw[tsum_mul_right,b5 s M])
 have x:(exp (-((M+1:ℕ):ℝ)*c)/(1-q))*V≤a-(1+q):=(g9 j).mp l;have v:1≤(1-q^(k+1))/(1-q):=by
  rw[one_le_div y]
  have:q^(k+1)≤q:=(lV h.le g.le (by omega:1≤k+1)).trans_eq (md q)
  linarith only[this]
 have u:a-(1+q)≤(a-(1+q))*((1-q^(k+1))/(1-q)):= le_mul_of_one_le_right (by linarith only[o]) v
 change _≤a*((1-q^(k+1))/(1-q));linarith only[n,d,x,u]
private lemma cl {M : ℕ} {q : ℝ} (c : 0 < q) (a : q < 1) {f : ℕ → ℝ}
 (d : f 0 ≤ 1 / (1 - q)) (g : ∀ m ∈ dI M, f (m + 1) = q ^ (m + 1)) :
 ∑ b ∈ dI (M + 1), f b ≤ (1 + q) / (1 - q) := by
 have e:0<1-q:=by linarith only[a]
 rw[k6,eS rfl g];have j:(∑ m∈dI M,q^(m+1))=q*∑ m∈dI M,q^m:=(by rw[gP];exact eS rfl fun m _=>hW q m)
 rw[j,geom_sum_eq a.ne,show(q^M-1)/(q-1)=(1-q^M)/(1-q) by
  rw[div_eq_div_iff (sub_ne_zero.mpr a.ne) (sub_ne_zero.mpr a.ne.symm)];ring,
  ←i3]
 have h:q*(1-q^M)/(1-q)≤q/(1-q):= e9 (kv c.le (by linarith only[iq c.le M])) e.le
 linarith only[d,h,show 1/(1-q)+q/(1-q)=(1+q)/(1-q) by ring]
private noncomputable def cm (M : ℕ) (c B V : ℝ) (a k b : ℕ) : ℝ :=
  if 1 ≤ b ∧ b ≤ M ∧ a ≤ M ∧ k < b then 0
  else exp (b6 0 c B a b) * cg M (exp (-c)) V b (b9 M k b)
private lemma cn (M : ℕ) (b B V : ℝ) (a k m : ℕ) : cm M b B V a k (M + 1 + m) =
 (if a = M + 1 + m then exp B else exp (-((M + 1 + m : ℕ) : ℝ) * b)) * V := by
 unfold cm;rw[eX (by omega)];unfold cg b6;rw[fp (by omega:M<M+1+m),eX (by omega:M+1+m≠0)];split_ifs
 · rw[eP]
 · rw[mo,neg_mul]
private lemma co {M : ℕ} {b B V : ℝ} (e : 0 < b) (d : 1 ≤ V)
 (a k : ℕ) : Summable (fun m : ℕ => cm M b B V a k (M + 1 + m)) := by
 have g:Summable (fun m:ℕ=>exp (-((M+1+m:ℕ):ℝ)*b)*V):=
  (((fU M).mpr (b4 e).1).congr fun m=>by congr 1;push_cast;ring).mul_right V
 refine Summable.of_norm_bounded_eventually_nat g (js.mpr ⟨a,fun m hm=>?_⟩)
 have f:a≠M+1+m:=by omega
 have c:0≤exp (-((M+1+m:ℕ):ℝ)*b)*V:= fy (eE _).le (ll.trans d);rw[cn,eX f,Real.norm_of_nonneg c]
private lemma cp {M : ℕ} {c B V f : ℝ} (e : 0 < c) (g : 1 ≤ V) (a k : ℕ)
 (p : (∑ b ∈ dI (M + 1), cm M c B V a k b) + (∑' m : ℕ, cm M c B V a k (M + 1 + m)) ≤ f) :
 (∑' b : ℕ, if 1 ≤ b ∧ b ≤ M ∧ a ≤ M ∧ k < b then (0 : ic) else ofReal (exp (b6 0 c B a b) *
 cg M (exp (-c)) V b (b9 M k b))) ≤ ofReal f := by
 have q:exp (-c)<1:=gO.mpr (by linarith only[e])
 have d:∀ b,0≤cm M c B V a k b:=fun b=>by
  unfold cm;split_ifs
  · exact f7
  · exact fy (eE _).le (ll.trans (ch M (eE _).le q g _ _))
 have l:=co (M:=M) (B:=B) e g a k
 have j:Summable (cm M c B V a k):=(fU (M+1)).mp (l.congr fun m=>fD (cm M c B V a k) (kl (M+1) m))
 have o:∀ b,(if 1≤b∧b≤M∧a≤M∧k<b then (0:ic) else ofReal (exp (b6 0 c B a b)*
    cg M (exp (-c)) V b (b9 M k b)))=
   ofReal (cm M c B V a k b):=fun b=>by
  unfold cm;by_cases h:1≤b∧b≤M∧a≤M∧k<b
  · rw[fp h,fp h,ka]
  · rw[eX h,eX h]
 rw[mt o,←gD d j]
 have n:(∑' b:ℕ,cm M c B V a k b)=(∑ b∈dI (M+1),cm M c B V a k b)+ ∑' m:ℕ,cm M c B V a k (M+1+m):=by
  rw[←j.sum_add_tsum_nat_add (M+1)];congr 1
  exact mt fun m=>fD (cm M c B V a k) (kl m (M+1))
 exact eM (n.trans_le p)
private lemma cq {M : ℕ} {d B j V : ℝ} (l : 0 < d) (p : 1 ≤ V) (z : exp B < j)
 (x : 1 + exp (-d) < j) (u : 2 * (1 + exp (-d)) / ((1 - exp (-d)) * (j - exp B)) ≤ V)
 (v : exp (-((M + 1 : ℕ) : ℝ) * d) / (1 - exp (-d)) ≤ (j - exp B) / 2)
 (t : exp (-((M + 1 : ℕ) : ℝ) * d) / (1 - exp (-d)) ≤ (j - (1 + exp (-d))) / V)
 (a k : ℕ) (E : k ≤ M) (D : 1 ≤ a → a ≤ M → k = 0) :
 (∑' b : ℕ, if 1 ≤ b ∧ b ≤ M ∧ a ≤ M ∧ k < b then (0 : ic) else ofReal (exp (b6 0 d B a b) *
 cg M (exp (-d)) V b (b9 M k b))) ≤ ofReal (j * cg M (exp (-d)) V a k) := by
 let q:=exp (-d);have c:0<q:=eE _;have y:q<1:=gO.mpr (by linarith only[l])
 have n:0<1-q:=by linarith only[y]
 have o:0<V:=eO fr p;refine cp l p a k ?_
 let f:ℕ→ℝ:=cm M d B V a k
 have e:∀ m:ℕ,f (M+1+m)=
   (if a=M+1+m then exp B else exp (-((M+1+m:ℕ):ℝ)*d))*V:=
  cn M d B V a k
 change(∑ b∈dI (M+1),f b)+(∑' m:ℕ,f (M+1+m))≤_;by_cases g:M<a
 · have w:∑ b∈dI (M+1),f b≤(1+q)/(1-q):=
    cl c y (by
     dsimp only[f,cm,b6,cg];rw[eX (by omega),fp rfl,eX (Nat.not_lt_zero M),iI,g6]
     exact e9 (by linarith only[iq c.le (b9 M k 0+1)]) n.le)
     fun m C=>by
      have s:m+1≤M:=by have:=eN.mp C;omega
      dsimp only[f,cm,b6,b9,cg];rw[eX (by omega),eX (by omega),eX (by omega),eX (by omega),fp s]
      rw[eX (Nat.succ_ne_zero m),md,mA n.ne',gv,←fZ];congr 1;ring
   dsimp only[cg];rw[fp g];exact cj l o z u v (co l p a k) e w
 · have h:a≤M:=Nat.le_of_not_gt g;dsimp only[cg];rw[eX g]
   refine ck l p x t E ?_ (fun m C=>?_) (fun m=>by
    rw[e,eX (by omega:a≠M+1+m)])
   · dsimp only[f,cm,b6,b9,cg]
     rw[eX (by omega),fp rfl,eX (Nat.not_lt_zero M),fp rfl,iI,g6];refine e9 ?_ n.le
     have w:exp (-d)^(k+2)≤exp (-d)^(min M (k+1)+1):= lV c.le y.le (by omega);linarith only[w]
   · have s:m+1≤M:=by have:=eN.mp C;omega
     by_cases A:m<k
     · have w:a=0:=by by_contra hne;have:=D (by omega) h;omega
       rw[fp A];dsimp only[f,cm,b6,b9,cg]
       rw[eX (by omega),eX (by omega),eX (by rw[w];omega),
        eX (by omega),fp s,eX (Nat.succ_ne_zero m),md,
        mA n.ne',gv,←fZ]
       congr 1;ring
     · rw[eX A];dsimp only[f,cm];exact fp ⟨by omega,s,h,by omega⟩
private lemma cr {M : ℕ} (c : ℝ) {n B m V : ℝ} (N : 0 < n)
 (Q : 1 ≤ V) (J : exp B < m) (C : 1 + exp (-n) < m)
 (E : 2 * (1 + exp (-n)) / ((1 - exp (-n)) * (m - exp B)) ≤ V)
 (I : exp (-((M + 1 : ℕ) : ℝ) * n) / (1 - exp (-n)) ≤ (m - exp B) / 2)
 (K : exp (-((M + 1 : ℕ) : ℝ) * n) / (1 - exp (-n)) ≤ (m - (1 + exp (-n))) / V)
 (a : ℕ) {L : ℕ} (hL : 1 ≤ L) : d7 (b8 M) (dV c n B) a L ≤ ofReal (exp ((L : ℝ) * c + max 0 B) *
 max (1 / (1 - exp (-n))) V * m ^ (L - 1)) := by
 let q:=exp (-n);have H:0≤q:=(eE _).le;have U:q<1:=gO.mpr (by linarith only[N])
 classical
 have A:0≤m:=by linarith only[C,H]
 let d:e7 ℕ→ℝ:=fun w=>
  ((List.range (w.length-1)).map fun k=> exp (b6 0 n B (w.getD k 0) (w.getD (k+1) 0))).prod
 let o:e7 ℕ→Prop:=fun w=> w.head?=some a∧∃ x∈b8 M,dX w x 0
 have R:∀ t:ℕ,
   (∑' w:{w:e7 ℕ//w.length=t+1},if o w.1 then ofReal (d w.1 *
     cg M q V (w.1.getLast (fd (by rw[w.2];omega))) (ca M w.1))
    else 0)≤
   ofReal (max (1/(1-q)) V*m^t):=by
  intro t;induction t with
  | zero=>
   let f:{w:e7 ℕ//w.length=1}:=⟨[a],rfl⟩
   have l:∀ w:{w:e7 ℕ//w.length=1},w≠f →
     (if o w.1 then ofReal (d w.1 * cg M q V (w.1.getLast (fd (by rw[w.2];omega)))
       (ca M w.1)) else 0)=0:=by
    intro⟨w,G⟩ p
    cases w with
    | nil=>simp only[fb] at G;omega
    | cons b tl=>
     have v:tl=[]:=jn (by simpa using G);subst v;have s:b≠a:=fun h=>p (f6 (by simp only[f,h]))
     rw[eX];rintro⟨W,_⟩;simp only[kY,Option.some.injEq] at W;exact s W
   rw[tsum_eq_single f l,kf,gv];split_ifs
   · refine eM ?_
     have s:d [a]=1:=by simp only[d,e8,fO,List.range_zero,ib,g8]
     rw[s,g6];exact ci M H U _ _
   · exact ke
  | succ t ih=>
   let e:({u:e7 ℕ//u.length=t+1} × ℕ)≃{w:e7 ℕ//w.length=t+2}:=
    { toFun:=fun⟨u,b⟩=>⟨u.1++[b],by simp only[eK,u.2,e8]⟩,
      invFun:=fun w=>
        have p:w.1≠[]:=fd (by rw[w.2];omega)
        ⟨⟨w.1.dropLast,by simp only[List.length_dropLast,w.2];omega⟩,w.1.getLast p⟩,
      left_inv:=fun⟨⟨u,hu⟩,b⟩=>by ext<;>simp only[List.dropLast_concat,l6],
      right_inv:=fun⟨w,G⟩=>by apply f6;exact jy (fd (by rw[G];omega)) }
   rw[←Equiv.tsum_eq e,kj]
   have D:∀ u:{u:e7 ℕ//u.length=t+1},
     (∑' b:ℕ,if o (u.1++[b]) then ofReal (d (u.1++[b])* cg M q V ((u.1++[b]).getLast (jO _
        (jM b []))) (ca M (u.1++[b]))) else 0)≤
      ofReal m *
       (if o u.1 then ofReal (d u.1 * cg M q V (u.1.getLast (fd (by rw[u.2];omega)))
         (ca M u.1)) else 0):=by
    intro u;have z:u.1≠[]:=fd (by rw[u.2];omega);by_cases s:o u.1
    · rw[fp s];let p:=u.1.getLast z;let k:=ca M u.1
      have f:0≤d u.1:=
       lI fun y l=>by
        rcases kn.mp l with⟨_,_,rfl⟩;exact(eE _).le
      have Z:∀ b:ℕ,
        (if o (u.1++[b]) then ofReal (d (u.1++[b])* cg M q V ((u.1++[b]).getLast (jO _
          (jM b []))) (ca M (u.1++[b]))) else 0)≤
        ofReal (d u.1)*
         (if 1≤b∧b≤M∧p≤M∧k<b then 0 else ofReal (exp (b6 0 n B p b)* cg M q V b (b9 M k b))):=by
       intro b;by_cases P:o (u.1++[b])
       · rw[fp P];rcases P with⟨_,x,T,l⟩;have S:¬(1≤b∧b≤M∧p≤M∧k<b):=by
          rintro⟨X,aq,_,Y⟩
          have F:x ((t+1:ℕ):ℤ)=b:=by
           have:=l ⟨t+1,by simp only[eK,u.2,e8];omega⟩
           simpa only[eP,eC,eH (by omega:u.1.length≤t+1),u.2,fO,ip] using this
          have an:au x 0 (t+1)=u.1:=by
           refine fa (by rw[av,u.2]) fun i hi1 v=>?_
           rw[a3]
           have:=l ⟨i,by simp only[eK,u.2,e8];omega⟩
           simpa only[eP,eC,eF v] using this
          have v:=cf T (by omega:1≤t+1) (F▸X) (F▸aq);rw[F,an] at v;exact absurd v (not_le.mpr Y)
         rw[eX S,l6,cb M z b];have v:d (u.1++[b])=d u.1*exp (b6 0 n B p b):=by
          dsimp only[d];have F:(u.1++[b]).length-1=t+1:=(by simp only[eK,u.2,e8];omega)
          have X:u.1.length-1=t:=by omega
          rw[F,X,jz,ig,iw,mh,List.prod_singleton];congr 1
          · congr 1;refine kb fun j Y=>?_
            have hjt:j<t:=mi.mp Y
            simp only[eD,gX (by omega:j<u.1.length),gX (by omega:j+1<u.1.length)]
          · congr 2
            · rw[eD,gX (by omega:t<u.1.length),eG (by omega:t<u.1.length),eT]
              dsimp only[p];rw[List.getLast_eq_getElem];congr 1;omega
            · rw[eD,jP (by omega:u.1.length≤t+1),u.2,fO,kc,eT]
         rw[v,gY,fl f]
       · rw[eX P];exact ke
      refine(fA Z).trans ?_
      rw[f2]
      have v:=cq N Q J C E I K p k (cc M u.1) (cd z rfl);refine(mul_le_mul_right v _).trans ?_
      rw[←fl f,←fl A];exact eM (jD (by ring))
    · rw[eX s,kx];have p:∀ b:ℕ,¬ o (u.1++[b]):=by
       rintro b ⟨W,x,T,l⟩;apply s
       refine⟨?_,x,T,fun i=>?_⟩
       · cases hu:u.1 with
         | nil=>exact absurd hu z
         | cons c tl=>simpa only[hu,f0,kY] using W
       · have:=l ⟨i.1,by simp only[eK,e8];omega⟩
         simpa only[eC,eF i.2] using this
      simp only[p,↓reduceIte,tsum_zero,f7]
   refine(fA fun u=>D u).trans ?_
   rw[f2];refine(mul_le_mul_right ih _).trans ?_
   rw[←fl A]
   exact eM (by rw[gz];linarith only[show m*(max (1/(1-q)) V*m^t)=max (1/(1-q)) V*(m^t*m) by ring])
 obtain⟨t,rfl⟩:∃ t,L=t+1:=⟨L-1,by omega⟩;simp only[gK];dsimp only[d7,returnPartition]
 have O:∀ w:{w:e7 ℕ//w.length=t+1},
   (⨆ (x:ℤ→ℕ) (_:x∈b8 M) (_:dX w.1 x 0) (_:x 0=a) (_:x (((t+1:ℕ):ℤ))=a),
     ofReal (exp (dH (dV c n B) (t+1) x)))≤
   ofReal (exp (((t+1:ℕ):ℝ)*c+max 0 B))*
    (if o w.1 then ofReal (d w.1 * cg M q V (w.1.getLast (fd (by rw[w.2];omega)))
      (ca M w.1)) else 0):=by
  intro w;refine fx fun x=>fx fun T=>fx fun l=>fx fun v=> fx fun _=>?_
  have s:o w.1:=by
   refine⟨?_,x,T,l⟩
   have p:=l ⟨0,by rw[w.2];omega⟩;simp only[fQ,gq,eC] at p;cases G:w.1 with
   | nil=>have:=w.2;simp only[G,fb] at this;omega
   | cons b tl=>simp only[G,eR] at p;simp only[kY,←p,v]
  rw[fp s,←fl (eE _).le];refine eM ?_
  have z:dH (dV c n B) (t+1) x =
    ((t+1:ℕ):ℝ)*c+dV 0 n B x + ∑ k∈dI t,b6 0 n B (w.1.getD k 0) (w.1.getD (k+1) 0):=by
   dsimp only[dH,birkhoffSum];have D:∀ j,dV c n B (dP^[j] x)=c+dV 0 n B (dP^[j] x):= fun j=>b2 c n
    B _;simp_rw[D];rw[fM,f5,f9,fo,k6,hX,id_eq,li];congr 1;rw[add_comm];congr 1
   refine eS rfl fun k F=>?_
   have G:k<t:=eN.mp F;rw[b7];have p:=l ⟨k,by rw[w.2];omega⟩;have s:=l ⟨k+1,by rw[w.2];omega⟩
   simp only[eP,eC] at p s;rw[p,s,eD,eD,eG (by rw[w.2];omega),eG (by rw[w.2];omega),eT,eT]
  have l:d w.1 =exp (∑ k∈dI t,b6 0 n B (w.1.getD k 0) (w.1.getD (k+1) 0)):=by
   dsimp only[d];rw[w.2,gK,ko]
   generalize (fun k=>exp (b6 0 n B (w.1.getD k 0) (w.1.getD (k+1) 0)))=g;clear * -;induction t with
   | zero=>simp
   | succ k ih=>rw[jz,ig,iw,ih,ky];simp
  have p:dV 0 n B x≤max 0 B:=by
   dsimp only[dV,diagPotential];split_ifs
   · exact fm 0 B
   · rw[eP];exact fg 0 B
   · rw[mo];exact(neg_nonpos.mpr (fy (eU _) N.le)).trans (fm 0 B)
  have s:1≤cg M q V (w.1.getLast (fd (by rw[w.2];omega))) (ca M w.1):=ch M H U Q _ _
  have f:0≤d w.1:=lI (by
   rintro _ h;rcases kn.mp h with⟨_,_,rfl⟩;exact(eE _).le)
  rw[z,fN,fN,←l,fN,gY,gY];have D:exp (dV 0 n B x)≤exp (max 0 B):=f8.mpr p
  have F:d w.1≤d w.1*cg M q V
    (w.1.getLast (fd (by rw[w.2];omega))) (ca M w.1):=
   le_mul_of_one_le_right f s
  exact eI (mG D F f (eE _).le) (eE _).le
 refine(fA O).trans ?_
 rw[f2];refine(mul_le_mul_right (R t) _).trans ?_
 rw[←fl (eE _).le,gY]
/-- Two-block local constancy, continuity, two-cylinder local Hölder regularity, uniform vanishing
variation, global upper bound, and finite full-shift periodic and return Gurevich pressure of
`diagPotential c γ B` (`γ > 0`). -/
theorem diagPotential_regularity_and_fullShift_bound (c : ℝ) {γ : ℝ} (hγ : 0 < γ) (B : ℝ) :
    (∀ x y : ℤ → ℕ, x 0 = y 0 → x (-1) = y (-1) →
        diagPotential c γ B x = diagPotential c γ B y) ∧
      Continuous (diagPotential c γ B) ∧
      IsTwoCylinderHolder (diagPotential c γ B) ∧
      HasUniformVanishingVariation (diagPotential c γ B) ∧
      IsBoundedAbove (diagPotential c γ B) ∧
      (∀ x : ℤ → ℕ, diagPotential c γ B x ≤ max c (c + B)) ∧
      gurevichPressure (Set.univ : Set (ℤ → ℕ)) (diagPotential c γ B) ≤
        returnGurevichPressure (Set.univ : Set (ℤ → ℕ)) (diagPotential c γ B) ∧
      returnGurevichPressure (Set.univ : Set (ℤ → ℕ)) (diagPotential c γ B) ≤
        ((c + Real.log (1 + Real.exp B +
          Real.exp (-γ) / (1 - Real.exp (-γ))) : ℝ) : EReal) := by
 have o:∀ x y:ℤ→ℕ,x 0=y 0→x (-1)=y (-1)→
   dV c γ B x=dV c γ B y:=fun x y s f=>by
  simp only[diagPotential,s,f]
 have G:Continuous (dV c γ B):=by
  rw[i2];intro x;refine Metric.tendsto_nhds.mpr fun z l=>?_
  have n:IsOpen {y:ℤ→ℕ|y 0=x 0∧y (-1)=x (-1)}:=
   ((k1 ({x 0}:lP ℕ)).preimage (i0 (0:ℤ):Continuous fun y:ℤ→ℕ=>y 0)).inter
    ((k1 ({x (-1)}:lP ℕ)).preimage (i0 (-1:ℤ):Continuous fun y:ℤ→ℕ=>y (-1)))
  exact Filter.eventually_of_mem (n.mem_nhds ⟨rfl,rfl⟩) fun y ⟨s,f⟩=>by
   rw[o y x s f,dist_self];exact l
 have F:IsTwoCylinderHolder (dV c γ B):=by
  refine⟨1,fr,1/2,⟨by norm_num,by norm_num⟩,fun x y k R f=>?_⟩
  rw[o x y (f 0 (by simp only[abs_zero,eU]))
   (f (-1) (by simp only[abs_neg,abs_one];exact_mod_cast R)),jq,abs_zero]
  positivity
 have I:em (dV c γ B):=fun z l=>
  ⟨1,fun x y f=>by
   rw[o x y (f 0 (by norm_num)) (f (-1) (by norm_num)),jq,abs_zero]
   exact l.le⟩
 have p:∀ x:ℤ→ℕ,dV c γ B x≤max c (c+B):=fun x=>by
  dsimp only[dV,diagPotential];split_ifs
  · exact fm _ _
  · exact fg _ _
  · exact(sub_le_self c (fy (eU _) hγ.le)).trans (fm _ _)
 have P:(er:lP (ℤ→ℕ))=b8 0:=(by ext x;simp only[Set.mem_univ,b8,fj,true_iff];intro _ O Q;omega)
 let q:=exp (-γ);have M:0<q:=eE _;have S:q<1:=gO.mpr (by linarith only[hγ])
 have T:0<1-q:=by linarith only[S]
 let v:ℝ:=1+exp B+q/(1-q);have m:0<v:=by dsimp only[v];positivity
 have K:eb (er:lP (ℤ→ℕ)) (dV c γ B)≤ ((c+log v:ℝ):fW):=by
  refine fx fun a=>?_
  have n:∀ l:ℕ,(∑' b:ℕ,ofReal (exp (b6 0 γ B l b)))≤ofReal v:=by
   intro l;let g:ℕ→ℝ:=fun b=> (if b=0 then 1 else exp (-(b:ℝ)*γ))+ (if l≠0∧b=l then exp B else 0)
   have s:Summable g:=by
    refine Summable.add ?_ ?_
    · rw[←fU 1];simpa only[gb,↓reduceIte] using(b4 hγ).1
    · by_cases z:l=0
      · simp only[z,ne_eq,not_true_eq_false,false_and,↓reduceIte];exact summable_zero
      · simp only[z,ne_eq,gu,true_and];exact(hasSum_ite_eq l _).summable
   have A:∀ b:ℕ,exp (b6 0 γ B l b)≤g b:=fun b=>by
    dsimp only[b6,g];by_cases C:b=0
    · simp only[C,↓reduceIte,iI];split_ifs<;>linarith[eE B]
    · by_cases f:l=b
      · have D:l≠0:=f▸C;simp only[C,f,ne_eq,gu,and_self,↓reduceIte,eP]
        linarith only[(eE (-(b:ℝ)*γ)).le]
      · have D:b≠l:=Ne.symm f;simp only[C,f,D,and_false,↓reduceIte,mo,gq,neg_mul,f7]
   have f:∀ b,0≤g b:=fun b=> iF (eE _).le (A b);refine(fA fun b=>eM (A b)).trans ?_
   rw[←gD f s];refine eM ?_
   have C:Summable (fun b:ℕ=>if b=0 then (1:ℝ) else exp (-(b:ℝ)*γ)):=by
    rw[←fU 1];simpa only[gb,↓reduceIte] using(b4 hγ).1
   have E:Summable (fun b:ℕ=>if l≠0∧b=l then exp B else 0):=by
    by_cases z:l=0
    · simp only[z,ne_eq,not_true_eq_false,false_and,↓reduceIte];exact summable_zero
    · simp only[z,ne_eq,gu,true_and];exact(hasSum_ite_eq l _).summable
   rw[Summable.tsum_add C E,←C.sum_add_tsum_nat_add 1];simp only[mB,jl,↓reduceIte,gb]
   have J:(∑' i:ℕ,exp (-((i+1:ℕ):ℝ)*γ))=q/(1-q):=(b4 hγ).2
   have D:(∑' b:ℕ,if l≠0∧b=l then exp B else 0)≤exp B:=by
    by_cases z:l=0
    · simp only[z,ne_eq,not_true_eq_false,false_and,↓reduceIte,tsum_zero];exact(eE B).le
    · simp only[z,ne_eq,gu,true_and,tsum_ite_eq,f7]
   dsimp only[v];rw[J];linarith only[D]
  let f:e7 ℕ→ℝ:=fun w=>
   ((List.range (w.length-1)).map fun k=> exp (b6 0 γ B (w.getD k 0) (w.getD (k+1) 0))).prod
  have z:∀ t:ℕ,(∑' w:{w:e7 ℕ//w.length=t+1},if w.1.head?=some a then ofReal (f w.1) else 0)≤
    ofReal (v^t):=by
   intro t;induction t with
   | zero=>
    let s:{w:e7 ℕ//w.length=1}:=⟨[a],rfl⟩
    rw[tsum_eq_single s (fun⟨w,E⟩ A=>by
     cases w with
     | nil=>simp only[fb] at E;omega
     | cons b tl=>
      have C:tl=[]:=jn (by simpa using E);subst C;rw[eX];simp only[kY,Option.some.injEq]
      exact fun h=>A (f6 (by simp only[s,h])))]
    simp only[s,kY,↓reduceIte,f,e8,fO,List.range_zero,ib,g8,kf,f7]
   | succ t ih=>
    let e:({u:e7 ℕ//u.length=t+1} × ℕ)≃{w:e7 ℕ//w.length=t+2}:=
     { toFun:=fun⟨u,b⟩=>⟨u.1++[b],by simp only[eK,u.2,e8]⟩,
       invFun:=fun w=>
         ⟨⟨w.1.dropLast,by simp only[List.length_dropLast,w.2];omega⟩,
          w.1.getLast (fd (by rw[w.2];omega))⟩,
       left_inv:=fun⟨⟨u,s⟩,b⟩=>by ext<;>simp only[List.dropLast_concat,l6],
       right_inv:=fun⟨w,E⟩=>by apply f6;exact jy (fd (by rw[E];omega)) }
    rw[←Equiv.tsum_eq e,kj]
    refine(fA (g:=fun u=> (if u.1.head?=some a then ofReal (f u.1) else 0)*ofReal v)
     fun u=>?_).trans ?_
    · have C:u.1≠[]:=fd (by rw[u.2];omega)
      have J:∀ b,(u.1++[b]).head?=u.1.head?:=fun b=>by
       rcases List.exists_cons_of_ne_nil C with⟨d,tl,s⟩;rw[s];rfl
      simp_rw[e,Equiv.coe_fn_mk,J];by_cases D:u.1.head?=some a
      · simp only[D,↓reduceIte]
        have s:0≤f u.1:=lI fun y N=>by
         rcases kn.mp N with⟨_,_,rfl⟩;exact(eE _).le
        have A:∀ b,f (u.1++[b])=
          f u.1*exp (b6 0 γ B (u.1.getD t 0) b):=fun b=>by
         dsimp only[f]
         rw[show(u.1++[b]).length-1=t+1 by
            simp only[eK,u.2,e8];omega,
          show u.1.length-1=t by omega,
          jz,ig,iw,mh,
          List.prod_singleton]
         congr 1
         · congr 1;refine kb fun j U=>?_
           have V:j<t:=mi.mp U;simp only[eD,gX (by omega:j<u.1.length),gX (by omega:j+1<u.1.length)]
         · congr 2
           · simp only[eD,gX (by omega:t<u.1.length)]
           · simp only[eD,jP (by omega:u.1.length≤t+1),u.2,fO,kc,eT]
        simp_rw[A,fl s];rw[f2];exact mx f7 (n _)
      · simp only[D,↓reduceIte,ly,tsum_zero,f7]
    · rw[lo];refine(mx ih f7).trans ?_
      rw[←fl (iq m.le t),gz]
  have A:∀ L≥1,d7 er (dV c γ B) a L ≤ ofReal ((exp (max 0 B)/v)*(exp c*v)^L):=by
   intro L V;obtain⟨t,rfl⟩:∃ t,L=t+1:=⟨L-1,by omega⟩;dsimp only[d7,returnPartition]
   refine(fA (g:=fun w=> ofReal (exp (((t+1:ℕ):ℝ)*c+max 0 B))*
     (if w.1.head?=some a then ofReal (f w.1) else 0))
    fun w=>?_).trans ?_
   · refine fx fun x=>fx fun _=>fx fun s=>fx fun N=> fx fun _=>?_
     have D:w.1.head?=some a:=by
      have C:=s ⟨0,by rw[w.2];omega⟩;simp only[fQ,gq,eC] at C;cases E:w.1 with
      | nil=>have:=w.2;simp only[E,fb] at this;omega
      | cons b tl=>simp only[E,eR] at C;simp[←C,N]
     rw[fp D,←fl (eE _).le];refine eM ?_
     have C:f w.1 =exp (∑ k∈dI t,b6 0 γ B (w.1.getD k 0) (w.1.getD (k+1) 0)):=by
      dsimp only[f];rw[w.2,gK,ko]
      generalize (fun k=>exp (b6 0 γ B (w.1.getD k 0) (w.1.getD (k+1) 0)))=g
      clear * -;induction t with
      | zero=>simp
      | succ k ih=>rw[jz,ig,iw,ih,ky];simp
     rw[C,←fN];refine f8.mpr ?_
     dsimp only[dH,birkhoffSum];simp_rw[b2 c γ B]
     rw[fM,f5,f9,fo,k6,hX,id_eq,li];have J:dV 0 γ B x≤max 0 B:=by
      dsimp only[dV,diagPotential];split_ifs
      · exact fm _ _
      · rw[eP];exact fg _ _
      · rw[mo];exact(neg_nonpos.mpr (fy (eU _) hγ.le)).trans (fm _ _)
     have D:∑ k∈dI t,dV 0 γ B (dP^[k+1] x)=∑ k∈dI t,b6 0 γ B (w.1.getD k 0) (w.1.getD (k+1) 0):=by
      refine eS rfl fun k R=>?_
      have U:k<t:=eN.mp R;rw[b7];have O:=s ⟨k,by rw[w.2];omega⟩;have Q:=s ⟨k+1,by rw[w.2];omega⟩
      simp only[eP,eC] at O Q;rw[O,Q,eD,eD,eG (by rw[w.2];omega),eG (by rw[w.2];omega),eT,eT]
     rw[D];linarith only[J]
   · rw[f2];refine(mx f7 (z t)).trans ?_
     rw[←fl (eE _).le];refine eM (jD ?_)
     rw[fN,fZ,mul_pow,gz _ t];field_simp[m.ne'];exact(gz v t).symm
  have s:=bc (gW (eE _) m) (iL (eE c) m) ((eV 1).mono A);rwa[ji (eE c).ne' m.ne',gp] at s
 exact⟨o,G,F,I,⟨max c (c+B),p⟩,p,aQ er _,K⟩
private abbrev mL:=@diagPotential_regularity_and_fullShift_bound
/-- Closed-form periodic and return loop partition functions of `diagPotential c γ B` anchored at
`[1]` on `renewalShift`: `0` at `L = 1`, `exp (2 c - γ)` at `L = 2`, and
`exp (L c - γ) (1 + exp (-γ))^(L - 3)` for every `L ≥ 3`. -/
theorem renewalShift_diagPotential_partition (c γ B : ℝ) :
    gurevichPartition renewalShift (diagPotential c γ B) 1 1 = 0 ∧
      gurevichPartition renewalShift (diagPotential c γ B) 1 2 =
        ENNReal.ofReal (Real.exp (2 * c - γ)) ∧
      (∀ L ≥ 3, gurevichPartition renewalShift (diagPotential c γ B) 1 L =
        ENNReal.ofReal (Real.exp ((L : ℝ) * c - γ) * (1 + Real.exp (-γ)) ^ (L - 3))) ∧
      (∀ L ≥ 1, returnPartition renewalShift (diagPotential c γ B) 1 L =
        gurevichPartition renewalShift (diagPotential c γ B) 1 L) := by
 let q:=exp (-γ);let d:ℕ→ℝ:=fun a=>if a=0 then 1 else q^a
 have f:∀ a,0≤d a:=fun a=>by
  dsimp only[d];split_ifs;exacts [ll,(i1 (eE _) a).le]
 have b:=fun(L:ℕ) (e:1≤L)=>bO f (fun _ l k=>b3 c γ B l k) e
 have g:dR dK (dV c γ B) 1 1=0:=(by have:=(b 1 f7).1;simpa only[↓reduceIte] using this)
 have h:dR dK (dV c γ B) 1 2 =ofReal (exp (2*c-γ)):=by
  have:=(b 2 (by omega)).1
  simp only[show(2:ℕ)≠1 by omega,↓reduceIte,fO,bC,gv,kH] at this
  rw[this];congr 1;simp only[d,jI,↓reduceIte,md,gv,q];rw[←fN,sub_eq_add_neg]
 have j:∀ L≥3,dR dK (dV c γ B) 1 L =ofReal (exp ((L:ℝ)*c-γ)*(1+q)^(L-3)):=by
  intro L e
  have:=(b L (by omega)).1
  simp only[show L≠1 by omega,↓reduceIte] at this;rw[this,bH q (L-2) (by omega:L-2≤L)]
  simp only[show L-2≠0 by omega,↓reduceIte,show L-2-1=L-3 by omega]
  congr 1;simp only[d,jI,↓reduceIte,md,gv,q];rw[←fN,sub_eq_add_neg]
 exact⟨g,h,j,fun L e=>(b L e).2⟩
/-- Exact presentation-independent lower topological, lower Gurevich, and intrinsic periodic
Gurevich pressure `c + log (1 + exp (-γ))` of `diagPotential c γ B` (`γ > 0`) on `renewalShift`. -/
theorem renewalShift_diagPotential_lower_limit (c : ℝ) {γ : ℝ} (hγ : 0 < γ) (B : ℝ)
    {T : ℕ → List ℕ × ℕ} {N : ℕ → ℕ} (hT : IsTransitionPresentation renewalShift T N) :
    Tendsto (fun n : ℕ => topPressure (lowerShift T n) (diagPotential c γ B)) atTop
        (nhds ((c + Real.log (1 + Real.exp (-γ)) : ℝ) : EReal)) ∧
      Tendsto (fun n : ℕ => gurevichPressure (lowerShift T n) (diagPotential c γ B)) atTop
        (nhds ((c + Real.log (1 + Real.exp (-γ)) : ℝ) : EReal)) ∧
      (⨆ n : ℕ, topPressure (lowerShift T n) (diagPotential c γ B)) =
        ((c + Real.log (1 + Real.exp (-γ)) : ℝ) : EReal) ∧
      gurevichPressure renewalShift (diagPotential c γ B) =
        ((c + Real.log (1 + Real.exp (-γ)) : ℝ) : EReal) ∧
      (∃ n : ℕ, ⊥ < topPressure (lowerShift T n) (diagPotential c γ B)) := by
 have b:exp (-γ)≤1:=(gO.mpr (by linarith only[hγ])).le
 have a:=bY (eE (-γ)) b (fun _ d k=>b3 c γ B d k) hT;have e:∃ n:ℕ,⊥<dT (dQ T n) (dV c γ B):=by
  have d:(⊥:fW)<((c+log (1+exp (-γ)):ℝ):fW):= jN _;exact((gH.mp a.2.2.1).1 _ d).exists
 exact⟨a.2.2.1,a.2.2.2.1,a.1,a.2.2.2.2.1,e⟩
private abbrev mM:=@renewalShift_diagPotential_lower_limit
private lemma cs (c : ℝ) {X : ℝ} (cM : 0 < X) (B : ℝ)
 (c2 : ∀ x : ℤ → ℕ, dV c X B x ≤ max c (c + B)) (n a : ℕ) : d4 (dM dO n) (dV c X B) a =
 dN (dM dO n) (dV c X B) := by
 let u:=dV c X B;refine fB (k4 (d4 (dM dO n) u) a) (fx fun b=>?_)
 let Y:=dM dO n;let Mn:ℕ:=(dI n).sup fun i=>(dO i).foldr max 0;let K:ℕ:=max (max a b) Mn+2
 let g:ℕ:=2*K+1;let M:ℝ:=(2*(K:ℝ)+2)*c-((a:ℝ)+(b:ℝ))*X-max c (c+B)
 have Q:∀ L≥1,ofReal (exp M)*dR Y u b L ≤ dR Y u a (L+g):=by
  intro L hL;have dq:0<L+g:=by omega
  let q:(ℤ→ℕ)→e7 ℕ:=fun y=> ([a]++dL K 0)++au y 0 L++dL K 0
  have o:∀ y,(q y).length=L+g:=fun y=>by
   simp only[q,eK,e8,eL,av];omega
  have e:∀(y:ℤ→ℕ) (r:ℕ),r<L+g →
    (q y).getD r 0 =if r=0 then a else if r≤K then 0 else if r≤K+L then y (((r-(K+1):ℕ):ℤ))
     else 0:=by
   intro y r hr;have v:=o y;rw[eD,eG (by omega),eT];dsimp only[q];by_cases D:r=0
   · subst D;simp
   · by_cases F:r≤K
     · simp only[D,F,↓reduceIte];rw[eF (by simp[av];omega),eF (by simp;omega),eH (by simp;omega),e6]
     · by_cases G:r≤K+L
       · simp only[D,F,G,↓reduceIte];rw[eF (by simp[av];omega),eH (by simp;omega)]
         simp only[eK,e8,eL,a3,eP];congr 1;omega
       · simp only[D,F,G,↓reduceIte];rw[eH (by simp[av];omega),e6]
  let H:{y:ℤ→ℕ//y∈Y∧dP^[L] y=y∧y 0=b}→
    {z:ℤ→ℕ//z∈Y∧dP^[L+g] z=z∧z 0=a}:=fun y=>
   let z:=a9 (q y.1)
   ⟨z,by
    have C:∀ j:ℤ,z j=(q y.1).getD (j % ((L+g:ℕ):ℤ)).toNat 0:=by
     intro j;have O:0≤j % ((L+g:ℕ):ℤ)∧j % ((L+g:ℕ):ℤ)<((L+g:ℕ):ℤ):=⟨fi j (by omega),fV j (by omega)⟩
     have v:(j % ((L+g:ℕ):ℤ)).toNat<(q y.1).length:=(by rw[o];omega)
     have S:(q y.1).length≠0:=by rw[o];omega
     dsimp only[z,a9];rw[dif_neg S];simp only[o,eC,eD,eG v,eT]
    refine⟨?_,o y.1▸ba (q y.1) (by rw[o];omega),?_⟩
    · intro i hi ⟨j₀,hocc⟩;let p:=i.unpair;let qq:=p.2.unpair;let m:=qq.1;let d:=min qq.2 m
      have W:dO i=(p.1+1)::(dL d 0++[m+1]):=rfl;have d2:m+1≤Mn:=by
       have A:(dO i).foldr max 0≤Mn:= fG (f:=fun j=>(dO j).foldr max 0) (eN.mpr hi)
       have w:m+1∈dO i:=by simp[W]
       have v:∀(l:e7 ℕ) (x:ℕ),x∈l→x≤l.foldr max 0:=by
        intro l;induction l with
        | nil=>intro _ h;cases h
        | cons J tl ih=>
         intro x I;rcases j5.mp I with rfl|E
         · exact fm _ _
         · exact(ih x E).trans (fg _ _)
       exact(v _ _ w).trans A
      have hdK:d+1<K:=by dsimp only[K,d];omega
      have bq:(dO i).length=d+2:=by simp[W]
      have N:z j₀=p.1+1:=by
       have:=hocc ⟨0,by omega⟩
       simpa only[fQ,gq,eC,W,eR] using this
      have T:z (j₀+((d+1:ℕ):ℤ))=m+1:=by
       have:=hocc ⟨d+1,by omega⟩
       simp only[eC,W,fX] at this;rw[eH (by simp)] at this;simp only[eL,fO,eR] at this;exact this
      let I:ℤ:=j₀+((d+1:ℕ):ℤ);let P:ℤ:=((L+g:ℕ):ℤ);have hP:0<P:=by dsimp only[P];omega
      let r:ℕ:=(I % P).toNat;have Z:r<L+g:=(by have:=fV I hP;have:=fi I hP.ne';omega);have
       U:(r:ℤ)=I % P:=gj (fi I hP.ne');have J:z I=(q y.1).getD r 0:=C I;rw[e y.1 r Z] at J
      have v:∀ s:ℕ,1≤s→s≤d+1 → z (I-(s:ℤ))=(q y.1).getD (if s ≤ r then r-s else L+g+r-s) 0:=by
       intro s hs1 R;rw[C];congr 1
       by_cases E:s ≤ r
       · have V:(I-(s:ℤ)) % P=((r-s:ℕ):ℤ):=by
          have w:(s:ℤ) % P=(s:ℤ):= fT (by omega) (by dsimp only[P,g];omega)
          rw[iT,←U,w,show((r:ℤ)-(s:ℤ))=((r-s:ℕ):ℤ) by omega,fT (by omega) (by dsimp only[P];omega)]
         rw[fp E,V,gc]
       · have V:(I-(s:ℤ)) % P=((L+g+r-s:ℕ):ℤ):=by
          have w:I-(s:ℤ)=(I/P-1)*P+((L+g+r-s:ℕ):ℤ):=by
           have A:=(jU I P).symm
           rw[←U] at A;dsimp only[P] at A ⊢;linarith only[A,
            show((L+g+r-s:ℕ):ℤ)=((L+g:ℕ):ℤ)+(r:ℤ)-(s:ℤ) by
             omega]
          rw[w,jE,fT (by omega) (by dsimp only[P,g];omega)]
         rw[eX E,V,gc]
      by_cases D:r=0
      · have w:=v (d+1) (by omega) f7;rw[eX (by omega),e y.1 _ (by omega)] at w
        simp only[D,show L+g+0-(d+1)≠0 by omega,show ¬(L+g+0-(d+1)≤K) by omega,
         show ¬(L+g+0-(d+1)≤K+L) by omega,↓reduceIte] at w
        rw[show I-((d+1:ℕ):ℤ)=j₀ by omega,N] at w;omega
      · by_cases F:r≤K
        · simp only[D,F,↓reduceIte] at J;rw[T] at J;omega
        · by_cases G:r≤K+L
          · let t:ℕ:=r-(K+1);by_cases htd:d+1≤t
            · apply y.2.1 i hi
              refine⟨((t-(d+1):ℕ):ℤ),fun A=>?_⟩
              have d1:A.1≤d+1:=by omega
              have E:=hocc A;have cw:j₀+(A.1:ℤ)=I-((d+1-A.1:ℕ):ℤ):=by omega
              rw[cw] at E;by_cases R:A.1=d+1
              · simp only[R,fO,fQ,mn] at E;simp only[D,F,G,↓reduceIte] at J
                rw[show((t-(d+1):ℕ):ℤ)+(A.1:ℤ)=(t:ℤ) by omega,←J,E]
              · have w:=v (d+1-A.1) (by omega) (by omega);rw[fp (by omega),e y.1 _ (by omega)] at w
                have aq:r-(d+1-A.1)≠0:=by omega
                have an:¬(r-(d+1-A.1)≤K):=by omega
                have c1:r-(d+1-A.1)≤K+L:=by omega
                simp only[aq,an,c1,↓reduceIte] at w;rw[←E,w];exact fD y.1 (by dsimp only[t];omega)
            · have w:=v (d+1) (by omega) f7;rw[fp (by omega),e y.1 _ (by omega)] at w
              have aq:r-(d+1)≠0:=by omega
              have an:r-(d+1)≤K:=by omega
              simp only[aq,an,↓reduceIte] at w;rw[show I-((d+1:ℕ):ℤ)=j₀ by omega,N] at w;omega
          · simp only[D,F,G,↓reduceIte] at J;rw[T] at J;omega
    · rw[C 0,kV,Int.toNat_zero,e y.1 0 dq,fp rfl]⟩
  have N:gJ H:=by
   intro A w J;have T:(H A).1=(H w).1:=fD Subtype.val J;ext j
   have C:=bb A.2.2.1 (by omega:0<L) j;have E:=bb w.2.2.1 (by omega:0<L) j
   let t:ℕ:=(j % (L:ℤ)).toNat;have R:t<L:=by
    have:=fV j (by omega:(0:ℤ)<L)
    have:=fi j (by omega:(L:ℤ)≠0);omega
   have G:(t:ℤ)=j % (L:ℤ):= gj (fi j (by omega:(L:ℤ)≠0));rw[C,E,←G];have I:=jC T (((K+1+t:ℕ):ℤ))
   have O:(((K+1+t:ℕ):ℤ) % ((L+g:ℕ):ℤ)).toNat=K+1+t:=(by rw[fT (by omega) (by omega),gc])
   have v:∀ y:{y:ℤ→ℕ//y∈Y∧dP^[L] y=y∧y 0=b},
     (H y).1 (((K+1+t:ℕ):ℤ))=y.1 (t:ℤ):=fun y=>by
    change a9 (q y.1) _ = _;have D:K+1+t<(q y.1).length:=by rw[o];omega
    simp only[a9,o,show L+g≠0 by omega,O,eC]
    have:=e y.1 (K+1+t) (by omega)
    rw[eD,eG D,eT] at this
    simp only[show K+1+t≠0 by omega,show ¬(K+1+t≤K) by omega,
     show K+1+t≤K+L by omega,↓reduceIte,jt] at this
    exact this
   rw[←v A,←v w,I]
  have E:∀ y:{y:ℤ→ℕ//y∈Y∧dP^[L] y=y∧y 0=b},M+dH u L y.1≤dH u (L+g) (H y).1:=by
   intro y;let z:=(H y).1
   have v:∀ r<L+g,z (r:ℤ)=(q y.1).getD r 0:=fun r hr=>by
    change a9 (q y.1) (r:ℤ)=_
    have O:((r:ℤ) % ((L+g:ℕ):ℤ)).toNat=r:=(by rw[fT (by omega) (by omega),gc])
    have D:r<(q y.1).length:=by rw[o];omega
    have S:(q y.1).length≠0:=by rw[o];omega
    dsimp only[a9];rw[dif_neg S];simp only[o,O,eC,eD,eG D,eT]
   have A:z (-1)=0:=by
    have w:=jC (show dP^[L+g] z=z from(H y).2.2.1) (-1)
    rw[aa,show(-1:ℤ)+((L+g:ℕ):ℤ)=((L+g-1:ℕ):ℤ) by
     omega] at w
    rw[←w,v (L+g-1) (by omega),e y.1 _ (by omega)]
    simp only[show L+g-1≠0 by omega,show ¬(L+g-1≤K) by omega,show ¬(L+g-1≤K+L) by omega,↓reduceIte]
   have O:c-(a:ℝ)*X≤u z:=by
    dsimp only[u,dV,diagPotential];rw[show z 0=a from(H y).2.2.2,A];split_ifs with h0 V
    · linarith only[fy (eU a) cM.le]
    · exact absurd V.symm h0
    · exact f7
   have G:c-(b:ℝ)*X≤u (dP^[K+1] z):=by
    dsimp only[u,dV,diagPotential]
    simp only[aa,eP,show(-1:ℤ)+((K+1:ℕ):ℤ)=(K:ℤ) by omega];have w:z (((K+1:ℕ):ℤ))=b:=by
     rw[v (K+1) (by omega),e y.1 (K+1) (by omega)]
     simp only[show K+1≠0 by omega,show ¬(K+1≤K) by omega,
      show K+1≤K+L by omega,↓reduceIte,fO,fQ,y.2.2.2]
    have C:z (K:ℤ)=0:=by
     rw[v K (by omega),e y.1 K (by omega)];simp only[show K≠0 by omega,f7,↓reduceIte]
    rw[w,C];split_ifs with h0 V
    · linarith only[fy (eU b) cM.le]
    · exact absurd V.symm h0
    · exact f7
   have I:∀ r∈dI K,u (dP^[1+r] z)=c:=fun r hr=>by
    have F:r<K:=eN.mp hr;dsimp only[u,dV,diagPotential];simp only[aa,eP];rw[v (1+r) (by omega),e
     y.1 (1+r) (by omega)];simp only[show 1+r≠0 by omega,show 1+r≤K by omega,↓reduceIte]
   have J:∀ r∈dI K,u (dP^[K+1+L+r] z)=c:=fun r hr=>by
    have F:r<K:=eN.mp hr;dsimp only[u,dV,diagPotential];simp only[aa,eP]
    rw[v (K+1+L+r) (by omega),e y.1 (K+1+L+r) (by omega)]
    simp only[show K+1+L+r≠0 by omega,show ¬(K+1+L+r≤K) by omega,
     show ¬(K+1+L+r≤K+L) by omega,↓reduceIte]
   have D:∀ t∈dI (L-1),u (dP^[K+2+t] z)=u (dP^[1+t] y.1):=by
    intro t F;have R:t<L-1:=eN.mp F;dsimp only[u,dV,diagPotential]
    have w:(dP^[K+2+t] z) 0=(dP^[1+t] y.1) 0:=by
     simp only[aa,eP];rw[v (K+2+t) (by omega),e y.1 (K+2+t) (by omega)]
     rw[eX (by omega),eX (by omega),fp (by omega)];exact fD y.1 (by omega)
    have C:(dP^[K+2+t] z) (-1)=(dP^[1+t] y.1) (-1):=by
     simp only[aa,show(-1:ℤ)+((K+2+t:ℕ):ℤ)=((K+1+t:ℕ):ℤ) by omega,
      show(-1:ℤ)+((1+t:ℕ):ℤ)=(t:ℤ) by omega]
     rw[v (K+1+t) (by omega),e y.1 (K+1+t) (by omega)]
     simp only[show K+1+t≠0 by omega,show ¬(K+1+t≤K) by omega,show K+1+t≤K+L by omega,↓reduceIte,jt]
    rw[w,C]
   have w:dH u (L+g) z =
     u z+(∑ r∈dI K,u (dP^[1+r] z))+u (dP^[K+1] z)+ (∑ t∈dI (L-1),u (dP^[K+2+t] z))+
      (∑ r∈dI K,u (dP^[K+1+L+r] z)):=by
    dsimp only[dH,birkhoffSum];have V:L+g=((1+K+1)+(L-1))+K:=by omega
    rw[V,hJ,hJ,hJ,hJ]
    have C:(∑ t∈dI (L-1),u (dP^[1+K+1+t] z))=
      ∑ t∈dI (L-1),u (dP^[K+2+t] z):=
     eS rfl fun t _=>by rw[show 1+K+1+t=K+2+t by omega]
    have F:(∑ r∈dI K,u (dP^[1+K+1+(L-1)+r] z))=
      ∑ r∈dI K,u (dP^[K+1+L+r] z):=
     eS rfl fun r _=>by rw[show 1+K+1+(L-1)+r=K+1+L+r by omega]
    rw[C,F,show 1+K=K+1 by omega];simp only[mB,jl,hX,id_eq,li]
   have C:dH u L y.1 =u y.1+∑ t∈dI (L-1),u (dP^[1+t] y.1):=by
    have F:L=1+(L-1):=by omega
    dsimp only[dH,birkhoffSum]
    have:∑ k∈dI L,u (dP^[k] y.1)=∑ k∈dI (1+(L-1)),u (dP^[k] y.1):=by rw[←F]
    rw[this,hJ,mB,jl,hX,id_eq]
   rw[w,C,eS rfl I,eS rfl J,eS rfl D,f5,f9,fo];have F:u y.1≤max c (c+B):=c2 y.1
   dsimp only[M];linarith only[O,G,F]
  dsimp only[dR,gurevichPartition];rw[←f2]
  refine iF (fA fun y=>?_) (fe N (fun z=>ofReal (exp (dH u (L+g) z.1))))
  rw[←fl (eE _).le,←fN];exact eM (f8.mpr (E y))
 exact be g (eE M) ((eV 1).mono Q)
/-- Exact finite cylinder-independent upper Gurevich pressure limit
`c + max B (log (1 + exp (-γ)))` of `diagPotential c γ B` (`γ > 0`) on `renewalShift`, together
with its universal lower bound across all valid forbidden-word presentations `F`. -/
theorem renewalShift_diagPotential_upper_limit (c : ℝ) {γ : ℝ} (hγ : 0 < γ) (B : ℝ) :
    (∀ n a : ℕ,
        gurevichPressureAt (upperShift renewalForbidden n) (diagPotential c γ B) a =
          gurevichPressure (upperShift renewalForbidden n) (diagPotential c γ B)) ∧
      (∀ n : ℕ, gurevichPressure (upperShift renewalForbidden n) (diagPotential c γ B) < ⊤) ∧
      Tendsto (fun n : ℕ =>
          gurevichPressure (upperShift renewalForbidden n) (diagPotential c γ B)) atTop
        (nhds ((c + max B (Real.log (1 + Real.exp (-γ))) : ℝ) : EReal)) ∧
      (⨅ n : ℕ, gurevichPressure (upperShift renewalForbidden n) (diagPotential c γ B)) =
        ((c + max B (Real.log (1 + Real.exp (-γ))) : ℝ) : EReal) ∧
      Tendsto (fun n : ℕ =>
          returnGurevichPressure (upperShift renewalForbidden n) (diagPotential c γ B)) atTop
        (nhds ((c + max B (Real.log (1 + Real.exp (-γ))) : ℝ) : EReal)) ∧
      (∀ F : ℕ → List ℕ, IsForbiddenPresentation renewalShift F → ∀ n : ℕ,
        ((c + max B (Real.log (1 + Real.exp (-γ))) : ℝ) : EReal) ≤
          gurevichPressure (upperShift F n) (diagPotential c γ B)) := by
 let o:=dV c γ B;let q:=exp (-γ);let p:ℝ:=c+max B (log (1+q));have g:0<q:=eE _
 have W:q<1:=gO.mpr (by linarith only[hγ]);have C:0<1-q:=by linarith only[W]
 have E:=mL c hγ B
 have cw:∀ n:ℕ,dN (dM dO n) o<⊤:=fun n=>
  gE ((aM (Set.subset_univ _) o).trans (E.2.2.2.2.2.2.1.trans E.2.2.2.2.2.2.2)) (iJ _)
 have aq:∀ n a:ℕ,d4 (dM dO n) o a =
   dN (dM dO n) o:=
  cs c hγ B E.2.2.2.2.2.1
 have s:∀ F:ℕ→e7 ℕ,ei dK F→∀ n:ℕ,(p:fW)≤dN (dM F n) o:=by
  intro F hF n;have h1:((c+log (1+q):ℝ):fW)≤dN (dM F n) o:=by
   have G:dK⊆dM F n:=fun x hx i _=>(hF.2 x).mp hx i
   have b:=(mM c hγ B mK.2.2.1).2.2.2.1;rw[←b];exact aM G o
  have h2:((c+B:ℝ):fW)≤dN (dM F n) o:=by
   let Mn:ℕ:=(dI n).sup fun i=>(F i).foldr max 0;let m:ℕ:=Mn+1;let O:ℤ→ℕ:=fun _=>m
   have Y:O∈dM F n:=by
    intro i I ⟨j,hocc⟩;have y:F i≠[]:=hF.1 i;have h0:=hocc ⟨0,l5.mpr y⟩;simp only[O,eC] at h0
    have e:m∈F i:=h0▸f4 _;have b:∀ l:e7 ℕ,m∈l→m≤l.foldr max 0:=by
     intro l;induction l with
     | nil=>intro h;cases h
     | cons J tl ih=>
      intro h;rcases j5.mp h with rfl|H
      · exact fm _ _
      · exact(ih H).trans (fg _ _)
    have:m≤Mn:=(b (F i) e).trans (fG (f:=fun i=>(F i).foldr max 0) (eN.mpr I))
    omega
   refine iF ?_ (k4 (d4 (dM F n) o) m)
   have c2:∀ L≥1,ofReal (1*(exp (c+B))^L)≤ dR (dM F n) o m L:=by
    intro L _
    let b:{x:ℤ→ℕ//x∈dM F n∧dP^[L] x=x∧x 0=m}:=⟨O,Y,by funext j;simp[O,aa],rfl⟩;refine iF ?_ (jx b)
    rw[g6,←fZ];refine eM (f8.mpr (jD ?_))
    dsimp only[dH,birkhoffSum]
    have:∀ k,o (dP^[k] O)=c+B:=fun _=>by
     dsimp only[o,dV,diagPotential,O];simp only[aa,show m≠0 by omega,↓reduceIte]
    change _ =∑ k∈dI L,o (dP^[k] O);simp only[this,f5,f9,fo]
   have I:∀ᶠ L in gf,dR (dM F n) o m L≠⊤:=
    (eV 1).mono fun L _=>by
     by_cases K:dR (dM F n) o m L=⊤
     · exact absurd K (by
        have X:dR (dM F n) o m L ≤
          d7 er o m L:=
         (aO _ o m (by omega)).trans (bf (Set.subset_univ _) o m L)
        refine fR ?_ X
        let Λ:ℝ:=1+exp B+q/(1-q);have e2:=W
        have:d7 (b8 0) o m L<⊤:=by
         let e:=max (exp B) (1+q)+2*(q/(1-q))+1;have T:exp B<e:=by
          dsimp only[e];linarith only[fm (exp B) (1+q),gW g C]
         have Q:1+q<e:=(by dsimp only[e];linarith only[fg (exp B) (1+q),gW g C])
         let y:=max 1 (2*(1+q)/((1-q)*(e-exp B)));let b:=e+(q/(1-q))*y;have P:exp B<b:=by
          have H:0<y:=eO fr (fm _ _);dsimp only[b];linarith only[T,iL (gW g C) H]
         have N:1+q<b:=(by have H:0<y:=eO fr (fm _ _);dsimp only[b];linarith only[Q,iL (gW g C) H])
         have cM:2*(1+q)/((1-q)*(b-exp B))≤y:=by
          refine iF ?_ (fg 1 _)
          have J:e≤b:=by
           have hp:0<(q/(1-q))*y:=iL (gW g C) (eO fr (fm 1 _));dsimp only[b];linarith only[hp]
          refine gN (by positivity) (iL C (by linarith only[T])) (eI (by linarith only[J]) C.le)
         have J:exp (-((0+1:ℕ):ℝ)*γ)/(1-q)=q/(1-q):=(by simp only[eP,iR,neg_mul,g6,q])
         have dq:exp (-((0+1:ℕ):ℝ)*γ)/(1-q)≤ (b-exp B)/2:=by
          rw[J];dsimp only[b,e];have H:0<y:=eO fr (fm _ _)
          linarith only[fm (exp B) (1+q),iL (gW g C) H]
         have H:exp (-((0+1:ℕ):ℝ)*γ)/(1-q)≤ (b-(1+q))/y:=by
          rw[J,g9 (eO fr (fm 1 _))];dsimp only[b];linarith only[Q]
         exact gE (cr c hγ (fm 1 _) P N cM dq H m (by assumption)) lF
        have b:(er:lP (ℤ→ℕ))=b8 0:=(by ext x;simp only[Set.mem_univ,b8,fj,true_iff];omega)
        rw[b];exact this.ne)
     · exact K
   have N:=bd fr (eE (c+B)) ((eV 1).mono c2) I;rwa[gp] at N
  dsimp only[p];rcases le_total B (log (1+q)) with b|b
  · rwa[max_eq_right b]
  · rwa[max_eq_left b]
 have D:∀ R>(0:ℝ),∃ A:ℕ,∀ n≥A,eb (dM dO n) o≤((p+R:ℝ):fW):=by
  intro R P;let y:ℝ:=exp (max B (log (1+q))+R);have b:0<y:=eE _
  have I:exp B<y:= kZ.mpr (by linarith only[fm B (log (1+q)),P]);have H:1+q<y:=by
   rw[←iz (by positivity:0<1+q)];exact kZ.mpr (by linarith only[fg B (log (1+q)),P])
  let V:ℝ:=max 1 (2*(1+q)/((1-q)*(y-exp B)));have X:1≤V:=fm _ _;have Q:0<V:=eO fr X
  let δ:ℝ:=min ((y-exp B)/2) ((y-(1+q))/V)
  have d1:0<δ:=lt_min (by linarith only[I]) (gW (by linarith only[H]) Q)
  have T:Tendsto (fun M:ℕ=>q^(M+1)/(1-q)) gf (nhds 0):=by
   have e:=(tendsto_pow_atTop_nhds_zero_of_lt_one g.le W).comp (tendsto_add_atTop_nat 1)
   simpa only[ju,zero_div] using e.div_const (1-q)
  obtain⟨M,hM⟩:∃ M:ℕ,q^(M+1)/(1-q)≤δ:=((gH.mp T).2 δ d1).exists.imp fun M h=>h.le
  have K:exp (-((M+1:ℕ):ℝ)*γ)=q^(M+1):=(by dsimp only[q];rw[←fZ];congr 1;ring)
  let S:fw ℕ:=((dI M).product ((dI M).product (dI M))).image fun t=>jA t.1 (jA t.2.1 t.2.2)
  let A:ℕ:=S.sup (fun i=>i+1);have G:∀ n≥A,dM dO n⊆b8 M:=by
   intro n Y x hx j hj1 c1 d hd1 d2 O;by_contra e3
   have hx1:1≤x (j-(d:ℤ)):=by omega
   have hx2:x (j-(d:ℤ))≤M:=by omega
   have hdm:d≤M:=d2.trans c1;let e:ℕ:=jA (x (j-(d:ℤ))-1) (jA (x j-1) (d-1))
   have ew:e∈S:=ff.mpr ⟨(x (j-(d:ℤ))-1,(x j-1,d-1)),lW.mpr ⟨eN.mpr (show x (j-(d:ℤ))-1<M by omega),
     lW.mpr ⟨eN.mpr (show x j-1<M by omega),eN.mpr (show d-1<M by omega)⟩⟩,rfl⟩
   have e0:e<n:=eO (fE e) ((fG (f:=fun i=>i+1) ew).trans Y);apply hx e e0
   have an:dO e =x (j-(d:ℤ))::(dL (d-1) 0++[x j]):=by
    simp only[renewalForbidden,e,l0,lj (by omega:d-1≤x j-1),
     show x (j-(d:ℤ))-1+1=x (j-(d:ℤ)) by omega,
     show x j-1+1=x j by omega]
   refine⟨j-(d:ℤ),fun J=>?_⟩
   simp only[eC,an];by_cases h0:J.1=0
   · simp only[h0,fQ,gq,eR]
   · obtain⟨u,hu⟩:∃ u,J.1=u+1:=⟨J.1-1,by omega⟩;simp only[hu,fX];by_cases e1:u<d-1
     · rw[eF (by simp only[eL];exact e1),e6,show j-(d:ℤ)+((u+1:ℕ):ℤ)=j-((d-1-u:ℕ):ℤ) by omega]
       exact O (d-1-u) (by omega) (by omega)
     · have bq:u=d-1:=by have h1:J.1<(dO e).length:=J.2;have h2:=fD List.length an;simp at h2;omega
       subst bq;rw[eH (by simp only[eL];exact f7)]
       simp only[eL,fO,ip,show j-(d:ℤ)+((d-1+1:ℕ):ℤ)=j by omega]
  refine⟨A,fun n Y=>?_⟩
  refine(bg (G n Y) o).trans (fx fun a=>?_)
  have e:∀ L≥1,d7 (b8 M) o a L ≤ ofReal ((exp (max 0 B)*max (1/(1-q)) V/y)* (exp c*y)^L):=by
   intro L G
   refine(cr c hγ X I H (fg _ _) (by rw[K];exact hM.trans (lk _ _))
    (by rw[K];exact hM.trans (lA _ _)) a G).trans ?_
   refine eM (jD ?_)
   obtain⟨t,rfl⟩:∃ t,L=t+1:=⟨L-1,by omega⟩;simp only[gK,q,fN,fZ,mul_pow,gz y t];field_simp[b.ne']
  have N:=bc (gW (iL (eE _) (eO (gW fr C) (fm _ _))) b) (iL (eE c) b) ((eV 1).mono e)
  rw[ji (eE c).ne' b.ne',gp,show log y=max B (log (1+q))+R from gp _,←li] at N;exact N
 have v:Tendsto (fun n:ℕ=> eb (dM dO n) o) gf (nhds (p:fW)):=by
  rw[gH];constructor
  · intro z y;exact fc fun n=>eO y ((s dO mK.2.1 n).trans (aQ _ o))
  · intro z y
    obtain⟨R,P,e⟩:∃ R>(0:ℝ),((p+R:ℝ):fW)<z:=by
     induction z using EReal.rec with
     | bot=>exact absurd y (not_lt_bot)
     | top=>exact⟨1,fr,iJ _⟩
     | coe r=>have b:p < r:=iA.mp y;exact⟨(r-p)/2,by linarith only[b],iA.mpr (by linarith only[b])⟩
    rcases D R P with⟨A,b⟩;exact(eV A).mono fun n Y=>gE (b n Y) e
 have w:Tendsto (fun n:ℕ=> dN (dM dO n) o) gf (nhds (p:fW)):=
  tendsto_of_tendsto_of_tendsto_of_le_of_le ft v (s dO mK.2.1) (fun n=>aQ _ o)
 have U:Antitone (fun n:ℕ=>dN (dM dO n) o):= fun _ _ b=>aM (a5 dO b) o
 have Z:(⨅ n:ℕ,dN (dM dO n) o)=(p:fW):= tendsto_nhds_unique (jS U) w;exact⟨aq,cw,w,Z,v,s⟩
/-- Exact realization of the entire finite upper-lower pressure gap cone `{(α, β) ∈ ℝ² : α ≤ β}` on
`renewalShift`: for every pair of real numbers `α ≤ β`, the two-block locally constant,
bounded-above, two-cylinder Hölder potential `diagPotential c 1 B` (with
`c = α - log (1 + exp (-1))` and `B = β - c`) has finite full-shift and cylinder-independent upper
Gurevich pressures, presentation-independent lower limit `α`, and upper limit `β`. -/
theorem renewalShift_realizes_full_finite_gap_cone (α β : ℝ) (hαβ : α ≤ β) :
    ∃ φ : (ℤ → ℕ) → ℝ,
      Continuous φ ∧
      IsTwoCylinderHolder φ ∧
      HasUniformVanishingVariation φ ∧
      IsBoundedAbove φ ∧
      gurevichPressure (Set.univ : Set (ℤ → ℕ)) φ < ⊤ ∧
      (∀ n a : ℕ,
        gurevichPressureAt (upperShift renewalForbidden n) φ a =
          gurevichPressure (upperShift renewalForbidden n) φ) ∧
      (∀ n : ℕ, gurevichPressure (upperShift renewalForbidden n) φ < ⊤) ∧
      (∀ (T : ℕ → List ℕ × ℕ) (N : ℕ → ℕ), IsTransitionPresentation renewalShift T N →
        Tendsto (fun n : ℕ => topPressure (lowerShift T n) φ) atTop (nhds (α : EReal)) ∧
          (⨆ n : ℕ, topPressure (lowerShift T n) φ) = (α : EReal) ∧
          (∃ n : ℕ, ⊥ < topPressure (lowerShift T n) φ)) ∧
      gurevichPressure renewalShift φ = (α : EReal) ∧
      Tendsto (fun n : ℕ => gurevichPressure (upperShift renewalForbidden n) φ) atTop
        (nhds (β : EReal)) ∧
      (⨅ n : ℕ, gurevichPressure (upperShift renewalForbidden n) φ) = (β : EReal) := by
 let e:ℝ:=log (1+exp (-1));let c:ℝ:=α-e;let B:ℝ:=β-c
 have d:c+log (1+exp (-1))=α:=by dsimp only[c,e];ring
 have k:e≤B:=by dsimp only[B,c];linarith only[hαβ]
 have f:c+max B (log (1+exp (-1)))=β:=(by change c+max B e=β;rw[max_eq_left k];dsimp only[B];ring)
 have b:=mL c fr B;have g:=renewalShift_diagPotential_upper_limit c fr B;have h:=mM c fr B mK.2.2.1
 refine⟨dV c 1 B,b.2.1,b.2.2.1,b.2.2.2.1,b.2.2.2.2.1,
  gE (b.2.2.2.2.2.2.1.trans b.2.2.2.2.2.2.2) (iJ _),
  g.1,g.2.1,fun T N l=>?_,?_,?_,?_⟩
 · have j:=mM c fr B l;rw[d] at j;exact⟨j.1,j.2.2.1,j.2.2.2.2⟩
 · simpa only[d] using h.2.2.2.1
 · simpa only[f] using g.2.2.1
 · simpa only[f] using g.2.2.2.1
private lemma ct {j : Type*} {n : (ℤ → j) → ℝ} (h : ev n) : eA n := by
 rcases h with⟨s,t,⟨f,l⟩,d,e⟩;refine⟨s,d,?_⟩
 classical
 have b:{a:j|¬ exp (t*s a)≤1}.Finite:=((gH.mp e.tendsto_cofinite_zero).2 1 fr).mono fun _ c=>c.le
 let g:j→ℝ:=fun a=> exp (t*s a)+if a∈b.toFinset then exp (s a) else 0
 have o:Summable g:=e.add (summable_of_ne_finset_zero fun a c=>eX c)
 refine iP (fun _=>(eE _).le) (fun a=>?_) o
 dsimp only[g];by_cases c:a∈b.toFinset
 · simp only[c,↓reduceIte];linarith only[(eE (t*s a)).le]
 · simp only[c,↓reduceIte,gq]
   have m:exp (t*s a)≤1:=(by by_contra hnot;exact c (b.mem_toFinset.mpr hnot))
   have k:s a≤0:=nonpos_of_mul_nonpos_right (l7.mp m) f;exact f8.mpr (by nlinarith only[k,f,l])
private lemma cu {b : Type*} [g3 b] [jh b] {f : (ℤ → b) → ℝ} (c : em f) : Continuous f := by
 rw[i2];intro x;refine Metric.tendsto_nhds.mpr fun g d=>?_
 rcases c (g/2) (half_pos d) with⟨K,l⟩;let S:fw ℤ:=Icc (-(K:ℤ)) (K:ℤ)
 have a:IsOpen {y:ℤ→b|∀ j∈S,y j=x j}:=by
  have e:{y:ℤ→b|∀ j∈S,y j=x j}=⋂ j∈S,(fun y:ℤ→b=>y j)⁻¹'{x j}:=(by ext y;simp only[fj,jm,gS,iM])
  rw[e];exact S.finite_toSet.isOpen_biInter fun j _=> (k1 {x j}).preimage (i0 j)
 refine Filter.eventually_of_mem (a.mem_nhds fun _ _=>rfl) fun y k=>?_
 rw[kp];exact gE (l y x fun j h=>k j (jo.mpr (l4.mp h))) (half_lt_self d)
private lemma cv {m : Type*} {j : (ℤ → m) → ℝ} (l : eB j) : em j := by
 rcases l with⟨C,hC,h,⟨d,e⟩,c⟩;intro g f;have a:Tendsto (fun k:ℕ=>C*h^k) gf (nhds 0):=by
  simpa only[kx] using(tendsto_pow_atTop_nhds_zero_of_lt_one d.le e).const_mul C
 obtain⟨K,n⟩:∃ K:ℕ,C*h^K<g:=((gH.mp a).2 g f).exists
 exact⟨K,fun x y b=> (c x y (b 0 (by simp only[abs_zero,eU])) K b).trans n.le⟩
private lemma cx {u S : ℝ} (b : 0 < u) (c : 0 < S) : u * log (S / u) ≤ S / exp 1 := by
 have e:0<S/(exp 1*u):=gW c (iL (eE 1) b);have a:=iB e
 rw[div_mul_eq_div_div,mu,jj (gW c b).ne' (eE 1).ne',gp] at a
 have d:=eI (show log (S/u)≤S/(exp 1*u) by
  rw[div_mul_eq_div_div,mu];linarith only[a]) b.le
 rwa[mul_div_assoc',kg (exp 1) u,mul_div_mul_left _ _ b.ne'] at d
private lemma cy {c : Type*} [Nonempty c] {s : c → ℝ} (g : Summable (fun a : c => exp (s a))) :
 0 < ∑' a : c, exp (s a) ∧ ∀ a : c, s a ≤ log (∑' b : c, exp (s b)) := by
 obtain⟨d⟩:=‹Nonempty c›
 have f:∀ a:c,exp (s a)≤∑' b:c,exp (s b):=fun a=> g.le_tsum a fun _ _=>(eE _).le
 have e:0<∑' b:c,exp (s b):=eO (eE (s d)) (f d);exact⟨e,fun a=>(Real.le_log_iff_exp_le e).mpr (f a)⟩
private lemma cz {o : Type*} (S : fw o) {p η : o → ℝ}
 (n : ∀ i ∈ S, 0 ≤ p i) (e : ∀ i ∈ S, 0 < η i) : (∑ i ∈ S, (dJ (p i) + p i * log (η i))) ≤
 if ∑ i ∈ S, p i = 0 then 0 else (∑ i ∈ S, p i) * log ((∑ i ∈ S, η i) / ∑ i ∈ S, p i) := by
 let P:ℝ:=∑ i∈S,p i;let H:ℝ:=∑ i∈S,η i;by_cases d:P=0
 · rw[fp d];have g:∀ i∈S,p i=0:=(sum_eq_zero_iff_of_nonneg n).mp d
   exact jD (ki fun i f=>by
    simp only[g i f,gA,ly,gq])
 · rw[eX d];have b:0<P:=ir (fK n) (Ne.symm d);have h:S.Nonempty:=hO fun s=>d (by simp[P,s])
   have a:0<H:=k5 e h
   suffices ∑ i∈S,(dJ (p i)+p i*log (η i)- p i*log (H/P))≤(∑ i∈S,η i)*(P/H)-P by
    have m:∑ i∈S,(dJ (p i)+p i*log (η i)- p i*log (H/P))=
      (∑ i∈S,(dJ (p i)+p i*log (η i)))-P*log (H/P):=by
     rw[iu,←iW]
    have g:H*(P/H)-P=0:=by rw[mul_div_cancel₀ _ a.ne',jq]
    linarith only[this,m,g]
   rw[iW,←iu];refine e4 fun i f=>?_
   by_cases j:p i=0
   · simp only[j,gA,ly,gq,mn];exact fy (e i f).le (gW b a).le
   · have c:0<p i:=ir (n i f) (Ne.symm j);have k:=iB (gW (iL (e i f) (gW b a)) c)
     have l:dJ (p i)+p i*log (η i)-p i*log (H/P)=p i*log (η i*(P/H)/p i):=by
      dsimp only[dJ,negMulLog]
      rw[jj (iL (e i f) (gW b a)).ne' c.ne',ji (e i f).ne' (gW b a).ne',
       jj b.ne' a.ne',jj a.ne' b.ne']
      ring
     rw[l];have q:=eI k c.le;rw[mD,mul_div_cancel₀ _ c.ne',gv] at q;linarith only[q]
private lemma cA {d : Type*} (S : fw d) {p c : d → ℝ}
 (e : ∀ i ∈ S, 0 ≤ p i) (a : ∀ i ∈ S, 0 < c i) : (∑ i ∈ S, (dJ (p i) + p i * log (c i))) ≤
 (∑ i ∈ S, c i) / exp 1 := by
 refine(cz S e a).trans ?_
 split_ifs with h0
 · exact gx (fK fun i f=>(a i f).le) (eE 1).le
 · have h:0<∑ i∈S,p i:=ir (fK e) (Ne.symm h0);have b:S.Nonempty:=hO fun g=>h0 (by simp[g])
   exact cx h (k5 a b)
private lemma cB {b : Type*} (S : fw b) {p s : b → ℝ}
 (c : ∀ i ∈ S, 0 ≤ p i) (a : ∑ i ∈ S, p i = 1) : (∑ i ∈ S, (dJ (p i) + p i * s i)) ≤
 log (∑ i ∈ S, exp (s i)) := by
 have h:=cz S c (η:=fun i=>exp (s i)) (fun _ _=>eE _);simp_rw[gp] at h
 simpa only[a,jI,↓reduceIte,div_one,g6] using h
private lemma cC {D : Type*} [DecidableEq D] (S A : fw D) {p s : D → ℝ}
 (y : ∀ i ∈ S, 0 ≤ p i) (t : ∑ i ∈ S, p i = 1) {Z q : ℝ} (_hZ : 0 < Z) (_hδ : 0 < q)
 (x : ∑ i ∈ S, exp (s i) ≤ Z) (n : ∑ i ∈ S \ A, exp (s i) ≤ q) : (∑ i ∈ S \ A, p i) * (-log q) ≤
 log 2 + max 0 (log Z) - ∑ i ∈ S, (dJ (p i) + p i * s i) := by
 let c:=S∩A;let d:=S\A;have k:Disjoint c d:=disjoint_sdiff_self_right.mono_left inter_subset_right
 have j:c∪d=S:=(by ext i;simp only[c,d,jZ,mem_inter,f1];by_cases h:i∈A<;>simp[h])
 let b:=∑ i∈c,p i;let a:=∑ i∈d,p i;have f:0≤b:=fK fun i o=>y i (mem_of_mem_inter_left o)
 have g:0≤a:=fK fun i o=>y i (sdiff_subset o);have m:b+a=1:=by rw[←lN k,j,t]
 have B:∑ i∈c,(dJ (p i)+p i*s i)≤ dJ b+max 0 (log Z):=by
  have h:=cz c (fun i o=>y i (mem_of_mem_inter_left o)) (η:=fun i=>exp (s i)) (fun _ _=>eE _)
  simp_rw[gp] at h;refine h.trans ?_
  split_ifs with h0
  · change(0:ℝ)≤_;simp only[b,h0,gA,eP];exact fm _ _
  · have l:0<b:=ir f (Ne.symm h0);have e:c.Nonempty:=hO fun z=>h0 (by simp[z])
    have u:∑ i∈c,exp (s i)≤Z:=(eQ inter_subset_left fun _ _ _=>(eE _).le).trans x;rw[jj (k5 (fun _
     _=>eE _) e).ne' l.ne',mD];dsimp only[dJ,negMulLog];have C:b*log (∑ i∈c,exp (s i))≤b*log Z:= eI
     (ie (k5 (fun _ _=>eE _) e) u) f;have F:b*log Z≤max 0 (log Z):=(eI (fg 0 (log Z)) f).trans (jf
     (fm 0 _) (by linarith only[m,g]));linarith only[C,F]
 have E:∑ i∈d,(dJ (p i)+p i*s i)≤ dJ a+a*log q:=by
  have h:=cz d (fun i o=>y i (sdiff_subset o)) (η:=fun i=>exp (s i)) (fun _ _=>eE _)
  simp_rw[gp] at h;refine h.trans ?_
  split_ifs with h0
  · change(0:ℝ)≤_;simp only[a,h0,gA,ly,gq];exact f7
  · have l:0<a:=ir g (Ne.symm h0);have e:d.Nonempty:=hO fun z=>h0 (by simp[z])
    rw[jj (k5 (fun _ _=>eE _) e).ne' l.ne',mD];dsimp only[dJ,negMulLog]
    have C:a*log (∑ i∈d,exp (s i))≤a*log q:= eI (ie (k5 (fun _ _=>eE _) e) n) g;linarith only[C]
 have v:dJ b+dJ a≤log 2:=by
  have h:=cB (dI 2) (p:=fun i=>if i=0 then b else a)
   (s:=fun _=>0) (fun i _=>by split_ifs<;>assumption)
   (by simp only[gF,kJ,kA,eP,↓reduceIte,jI,m])
  simpa only[gF,kJ,kA,eP,↓reduceIte,jI,kx,gq,iI,show(1:ℝ)+1=2 by norm_num] using h
 have w:∑ i∈S,(dJ (p i)+p i*s i)=(∑ i∈c,(dJ (p i)+p i*s i))+ (∑ i∈d,(dJ (p i)+p i*s i)):=by
  rw[←lN k,j]
 change a*(-log q)≤_;linarith only[w,B,E,v]
private lemma cD {A C y : Type*} [DecidableEq C] [DecidableEq y]
 (S : fw A) {p : A → ℝ} (v : ∀ i ∈ S, 0 ≤ p i) (k : ∑ i ∈ S, p i = 1) (f : A → C) (g : A → y)
 (D : ∀ i ∈ S, ∀ j ∈ S, f i = f j → g i = g j → i = j) : (∑ i ∈ S, dJ (p i)) ≤
 (∑ b ∈ S.image f, dJ (∑ i ∈ S with f i = b, p i)) +
 (∑ c ∈ S.image g, dJ (∑ i ∈ S with g i = c, p i)) := by
 let q:C→ℝ:=fun b=>∑ i∈S with f i=b,p i;let r:y→ℝ:=fun c=>∑ i∈S with g i=c,p i
 have t:∑ b∈S.image f,q b=1:=(by rw[←k];exact fq (fun _ h=>fC f h) p)
 have o:∑ c∈S.image g,r c=1:=(by rw[←k];exact fq (fun _ h=>fC g h) p)
 have l:∑ i∈S,q (f i)*r (g i)≤1:=by
  let pair:A→C × y:=fun i=>(f i,g i)
  have u:Set.InjOn pair ↑S:=fun i d j s h=> D i d j s (fD Prod.fst h) (fD Prod.snd h)
  have a:S.image pair⊆(S.image f)×ˢ(S.image g):=fun z w=>by
   rcases ff.mp w with⟨i,d,rfl⟩;exact lW.mpr ⟨fC f d,fC g d⟩
  calc
    ∑ i∈S,q (f i)*r (g i)
    =∑ z∈S.image pair,q z.1*r z.2:=(ja (f:=fun z:C × y=>q z.1*r z.2) u).symm
   _ ≤ ∑ z∈(S.image f)×ˢ(S.image g),q z.1*r z.2:=
     eQ a fun z _ _=> fy (fK fun i d=>v i (eJ.mp d).1) (fK fun i d=>v i (eJ.mp d).1)
   _ =(∑ b∈S.image f,q b)*(∑ c∈S.image g,r c):=by
     rw[sum_product,iW];exact eS rfl fun b _=>(gP (S.image g) r (q b)).symm
   _ = 1:=by rw[t,o,gv]
 have e:∑ i∈S,(dJ (p i)+p i*log (q (f i))+ p i*log (r (g i)))≤∑ i∈S,(q (f i)*r (g i)-p i):=by
  refine e4 fun i d=>?_
  by_cases u:p i=0
  · simp only[u,gA,ly,gq,mn];exact fy (fK fun j s=>v j (eJ.mp s).1) (fK fun j s=>v j (eJ.mp s).1)
  · have a:0<p i:=ir (v i d) (Ne.symm u)
    have w:0<q (f i):=eO a (jJ (fun j s=>v j (eJ.mp s).1) (eJ.mpr ⟨d,rfl⟩))
    have x:0 < r (g i):=eO a (jJ (fun j s=>v j (eJ.mp s).1) (eJ.mpr ⟨d,rfl⟩));have B:=eI (iB (gW
     (iL w x) a)) a.le;rw[mD,mul_div_cancel₀ _ a.ne',gv,jj (iL w x).ne' a.ne',ji w.ne' x.ne'] at B;
     dsimp only[dJ,negMulLog];linarith only[B]
 have n:∑ i∈S,p i*log (q (f i))=-(∑ b∈S.image f,dJ (q b)):=by
  rw[←fq (fun _ h=>fC f h),←kz];refine eS rfl fun b _=>?_
  have:∀ i∈S.filter (fun i=>f i=b),p i*log (q (f i))=p i*log (q b):= fun i d=>by rw[(eJ.mp d).2]
  rw[eS rfl this,←iW];dsimp only[dJ,negMulLog];ring
 have m:∑ i∈S,p i*log (r (g i))=-(∑ c∈S.image g,dJ (r c)):=by
  rw[←fq (fun _ h=>fC g h),←kz];refine eS rfl fun c _=>?_
  have:∀ i∈S.filter (fun i=>g i=c),p i*log (r (g i))=p i*log (r c):= fun i d=>by rw[(eJ.mp d).2]
  rw[eS rfl this,←iW];dsimp only[dJ,negMulLog];ring
 rw[fM,fM,iu,k,n,m] at e;linarith only[e,l]
private lemma cE {A M : Type*} [DecidableEq M] (U : e7 (A → M)) (S : fw A) {p : A → ℝ}
 (X : ∀ i ∈ S, 0 ≤ p i) (w : ∑ i ∈ S, p i = 1)
 (E : ∀ i ∈ S, ∀ j ∈ S, (∀ f ∈ U, f i = f j) → i = j) : (∑ i ∈ S, dJ (p i)) ≤
 (U.map fun f => ∑ b ∈ S.image f, dJ (∑ i ∈ S with f i = b, p i)).sum := by
 classical
 have o:∀(l:e7 (A→M)) (i j:A),l.map (fun k=>k i)=l.map (fun k=>k j)→∀ k∈l,k i=k j:=by
  intro l i j;induction l with
  | nil=>intro _ _ u;cases u
  | cons _ _ ih=>
   intro z k u;simp only[iv,List.cons.injEq] at z;rcases j5.mp u with rfl|v
   · exact z.1
   · exact ih z.2 k v
 induction U generalizing S p with
 | nil=>
  have u:∀ i∈S,dJ (p i)≤0:=fun i s=>by
   have v:p i=1:=by
    rw[←w,sum_eq_single i (fun j I J=>
     absurd (E j I i s fun _ h=>by cases h) J) (fun h=>absurd s h)]
   simp only[v,Real.negMulLog_one,f7]
  simpa only[ib,List.sum_nil] using sum_nonpos u
 | cons f tl ih=>
  let g:A→e7 M:=fun i=>tl.map fun h=>h i
  have F:=cD S X w f g fun i s j I Y Z=>
   E i s j I fun h N=>(j5.mp N).elim (fun e=>e▸Y) (o tl i j Z h)
  have P:S.Nonempty:=hO fun z=>by simp[z] at w
  let T:fw (e7 M):=S.image g;let d:e7 M→A:=fun c=> if u:∃ i∈S,g i=c then fH u else fH P
  have a:∀ c∈T,d c∈S∧g (d c)=c:=fun c u=>by
   have v:∃ i∈S,g i=c:=ff.mp u;simpa only[d,me v] using fS v
  have t:∀ n∈T,∀ m∈T,d n=d m→n=m:=fun n F m L z=>by
   rw[←(a n F).2,←(a m L).2,z]
  let R:fw A:=T.image d;let q:A→ℝ:=fun r=>∑ i∈S with g i=g r,p i
  have H:∀ r∈R,0≤q r:=fun _ _=>fK fun i s=>X i (eJ.mp s).1
  have G:∑ c∈T,dJ (∑ i∈S with g i=c,p i)=∑ r∈R,dJ (q r):=by
   dsimp only[R];rw[ja t];exact eS rfl fun c u=>by dsimp only[q];rw[(a c u).2]
  have D:∑ r∈R,q r=1:=by
   have F:∑ r∈R,q r=∑ c∈T,∑ i∈S with g i=c,p i:=by
    dsimp only[R];rw[ja t];exact eS rfl fun c u=>by dsimp only[q];rw[(a c u).2]
   rw[F,←w];exact fq (fun _ h=>fC g h) p
  have B:∀ x∈R,∀ y∈R,(∀ h∈tl,h x=h y)→x=y:=
   fun x F y L I=>by
    rcases ff.mp F with⟨n,v,rfl⟩;rcases ff.mp L with⟨m,u,rfl⟩
    have K:g (d n)=g (d m):=kb fun h N=>I h N;rw[(a n v).2,(a m u).2] at K;exact fD d K
  have L:=G.trans_le (ih R H D B)
  have C:(tl.map fun h=>∑ b∈R.image h,dJ (∑ r∈R with h r=b,q r))=
    (tl.map fun h=>∑ b∈S.image h,dJ (∑ i∈S with h i=b,p i)):=by
   refine kb fun h O=>?_
   have Q:∀ i∈S,h (d (g i))=h i:=fun i s=> o tl _ i (a (g i) (fC g s)).2 h O
   have N:R.image h=S.image h:=by
    ext b;simp only[R,T,ff]
    refine⟨fun⟨_,⟨_,⟨i,s,rfl⟩,rfl⟩,I⟩=> ⟨d (g i),(a _ (fC g s)).1,I⟩,
     fun⟨i,s,I⟩=>⟨d (g i),⟨g i,⟨i,s,rfl⟩,rfl⟩,(Q i s).trans I⟩⟩
   rw[N];refine eS rfl fun b _=>fD dJ ?_
   dsimp only[q]
   rw[←jc fun x I y K J=>iy.mpr fun i V W=>J (by
    rcases ff.mp (eJ.mp I).1 with⟨n,v,rfl⟩;rcases ff.mp (eJ.mp K).1 with⟨m,u,rfl⟩
    have z:=(eJ.mp V).2.symm.trans (eJ.mp W).2
    rw[(a n v).2,(a m u).2] at z;exact fD d z)]
   congr 1;ext i;simp only[eZ,eJ]
   refine⟨fun⟨r,⟨_,J⟩,s,u⟩=>⟨s,(o tl i r u h O).trans J⟩,fun⟨s,v⟩=>⟨d (g i),⟨fC d (fC g s),
     (Q i s).trans v⟩,s,(a _ (fC g s)).2.symm⟩⟩
  rw[C] at L;simp only[iv,List.sum_cons];linarith only[F,L]
private lemma cF {B : Type*} [DecidableEq B] (W : fw (e7 B)) (L : ℕ) (Z : ∀ w ∈ W, w.length = L)
 {p : e7 B → ℝ} (E : ∀ w ∈ W, 0 ≤ p w) (N : ∑ w ∈ W, p w = 1) (l : B → B) (d : B) :
 (∑ w ∈ W, dJ (p w)) - (∑ v ∈ W.image (List.map l), dJ (∑ w ∈ W with w.map l = v, p w)) ≤
 ∑ k ∈ dI L, ((∑ a ∈ W.image (fun w => w.getD k d), dJ (∑ w ∈ W with w.getD k d = a, p w)) -
 (∑ b ∈ W.image (fun w => l (w.getD k d)), dJ (∑ w ∈ W with l (w.getD k d) = b, p w))) := by
 let q:e7 B→ℝ:=fun v=>∑ w∈W with w.map l=v,p w;let G:ℕ→B→ℝ:=fun k a=>∑ w∈W with w.getD k d=a,p w
 let y:ℕ→B→ℝ:=fun k b=>∑ w∈W with l (w.getD k d)=b,p w
 let A:fw B:=(dI L).biUnion fun k=>W.image fun w=>w.getD k d
 let e:ℕ→B→ℝ:=fun k a=>if y k (l a)=0 then 0 else G k a/y k (l a)
 have s:∀ k a,0≤e k a:=fun k a=>by
  dsimp only[e];split_ifs
  · exact f7
  · exact gx (fK fun w o=>E w (eJ.mp o).1) (fK fun w o=>E w (eJ.mp o).1)
 have x:∀ k b,y k b≠0→∑ a∈A with l a=b,e k a≤1:=fun k b T=>by
  have n:0<y k b:=ir (fK fun w o=>E w (eJ.mp o).1) (Ne.symm T)
  have Q:∀ a∈A.filter (fun a=>l a=b),e k a=G k a/y k b:=fun a C=>by
   simp only[e,(eJ.mp C).2,T,↓reduceIte]
  rw[eS rfl Q,←lz,div_le_one n];dsimp only[G,y];rw[←jc (fun X _ Y _ M=>iy.mpr fun w I S=> M ((eJ.mp
   I).2.symm.trans (eJ.mp S).2))];refine eQ (fun w o=>?_) (fun w o _=>E w (eJ.mp o).1)
  rcases eZ.mp o with⟨a,C,j⟩;exact eJ.mpr ⟨(eJ.mp j).1,by rw[(eJ.mp j).2,(eJ.mp C).2]⟩
 have t:∀ v:e7 B,v.length=L → (∀ k<L,y k (v.getD k (l d))≠0)→
   ∑ w∈W with w.map l=v,(∏ k∈dI L,e k (w.getD k d))≤1:=by
  intro v hv an
  let j:ℕ→fw (e7 B):=fun m=>
   (List.range m).foldl (fun n k=>
    n.biUnion fun u=>(A.filter fun a=>l a=v.getD k (l d)).image (fun a=>u++[a]))
    {[]}
  have n:∀ r,j (r+1)=(j r).biUnion fun u=>
    (A.filter fun a=>l a=v.getD r (l d)).image (fun a=>u++[a]):=fun r=>by
   simp only[j,jz,List.foldl_append,List.foldl_cons,mg]
  have D:∀ r,∀ u∈j r,u.length=r:=by
   intro r;induction r with
   | zero=>intro u H;simp[j] at H;simp[H]
   | succ r F=>
    intro u H;rw[n r] at H;simp only[eZ,ff] at H;rcases H with⟨z,C,a,_,rfl⟩;simp only[eK,F z C,e8]
  have F:∀ m≤L,∑ u∈j m,(∏ k∈dI m,e k (u.getD k d))≤1:=by
   intro m;induction m with
   | zero=>intro _;simp[j]
   | succ m ih=>
    intro hm
    rw[n m,jc fun aq _ bq _ M=>iy.mpr fun z I S=>by
     simp only[ff] at I S;rcases I with⟨X,_,rfl⟩;rcases S with⟨Y,_,U⟩
     exact M (ia U.symm rfl)]
    refine(e4 fun u H=>?_).trans (ih (by omega))
    have R:u.length=m:=D m u H;rw[lJ fun _ _ _ _ U=> j6 (jv U)]
    have V:∀ a,(∏ k∈dI (m+1),e k ((u++[a]).getD k d))=
      (∏ k∈dI m,e k (u.getD k d))*e m a:=fun a=>by
     rw[ky];congr 1
     · refine mF rfl fun k hk=>?_
       have U:k<u.length:=R.symm▸eN.mp hk;simp only[eD,gX U]
     · simp only[eD,jP R.le,R,fO,kc,eT]
    simp_rw[V,←gP];exact kv (prod_nonneg fun k _=>s k _) (x m _ (an m (by omega)))
  have R:W.filter (fun w=>w.map l=v)⊆j L:=by
   intro w o;rcases eJ.mp o with⟨U,H⟩;have V:w.length=L:=Z w U
   suffices ∀ m≤L,w.take m∈j m by
    simpa only[lr V.le] using this L f7
   intro m;induction m with
   | zero=>intro _;simp[j]
   | succ m ih=>
    intro hm;rw[n m,j1 (by omega)]
    refine eZ.mpr ⟨w.take m,ih (by omega),ff.mpr ⟨w[m],eJ.mpr ⟨eZ.mpr ⟨m,eN.mpr (by omega),
      ff.mpr ⟨w,U,by
       simp[eG (by omega:m<w.length)]⟩⟩,
      by
        rw[←H];simp[eG (by omega:m<w.length)]⟩,rfl⟩⟩
  exact(eQ R fun _ _ _=> prod_nonneg fun k _=>s k _).trans (F L f7)
 let O:e7 B→ℝ:=fun w=>q (w.map l)*∏ k∈dI L,e k (w.getD k d);have K:∑ w∈W,O w≤1:=by
  rw[←fq (fun _ h=>fC (List.map l) h)];have n:∑ v∈W.image (List.map l),q v=1:=by
   rw[←N];exact fq (fun _ h=>fC (List.map l) h) p
  rw[←n];refine e4 fun v hv=>?_
  have Q:∀ w∈W.filter (fun w=>w.map l=v),
    O w=q v*∏ k∈dI L,e k (w.getD k d):=fun w o=>by
   dsimp only[O];rw[(eJ.mp o).2]
  rw[eS rfl Q,←gP];by_cases F:q v=0
  · simp only[F,ly,f7]
  · have j:0<q v:=ir (fK fun w o=>E w (eJ.mp o).1) (Ne.symm F);rcases ff.mp hv with⟨R,M,D⟩
    have U:v.length=L:=by rw[←D,List.length_map,Z R M]
    have H:∀ k<L,y k (v.getD k (l d))≠0:=fun k hk=>by
     have X:q v≤y k (v.getD k (l d)):=
      eQ (fun w o=>by
       rcases eJ.mp o with⟨I,S⟩;have V:w.length=L:=Z w I;refine eJ.mpr ⟨I,?_⟩
       rw[←S];simp[eG (by omega:k<w.length)])
       (fun w o _=>E w (eJ.mp o).1)
     exact(eO j X).ne'
    exact kv j.le (t v U H)
 have P:∑ w∈W,(if p w=0 then 0 else p w*log (O w/p w))≤0:=by
  refine(e4 (g:=fun w=>O w-p w) fun w o=>?_).trans (by rw[iu,N];linarith only[K])
  split_ifs with hp0
  · simp only[hp0,mn];exact fy (fK fun z C=>E z (eJ.mp C).1) (prod_nonneg fun k _=>s k _)
  · have n:0<p w:=ir (E w o) (Ne.symm hp0)
    have M:0<q (w.map l):=eO n (jJ (fun z C=>E z (eJ.mp C).1) (eJ.mpr ⟨o,rfl⟩))
    have j:0<∏ k∈dI L,e k (w.getD k d):=prod_pos fun k _=>by
     have F:0<G k (w.getD k d):=eO n (jJ (fun z C=>E z (eJ.mp C).1) (eJ.mpr ⟨o,rfl⟩))
     have D:0<y k (l (w.getD k d)):=eO n (jJ (fun z C=>E z (eJ.mp C).1) (eJ.mpr ⟨o,rfl⟩))
     simp only[e,D.ne',↓reduceIte];exact gW F D
    have H:=eI (iB (gW (iL M j) n)) n.le;rwa[mD,mul_div_cancel₀ _ n.ne',gv] at H
 have J:∑ w∈W,(if p w=0 then 0 else p w*log (O w/p w))=
   ((∑ w∈W,dJ (p w))- (∑ v∈W.image (List.map l),dJ (q v)))-
   ∑ k∈dI L,
    ((∑ a∈W.image (fun w=>w.getD k d),dJ (G k a))-
     (∑ b∈W.image (fun w=>l (w.getD k d)),dJ (y k b))):=by
  have I:∀{γ:Type _}[DecidableEq γ] (f:e7 B→γ),
    ∑ w∈W,p w*log (∑ z∈W with f z=f w,p z)=-(∑ c∈W.image f,dJ (∑ z∈W with f z=c,p z)):=by
   intro γ _ f;rw[←fq (fun _ h=>fC f h),←kz];refine eS rfl fun c _=>?_
   have:∀ w∈W.filter (fun w=>f w=c),
     p w*log (∑ z∈W with f z=f w,p z)=p w*log (∑ z∈W with f z=c,p z):=
    fun w o=>by rw[(eJ.mp o).2]
   rw[eS rfl this,←iW];dsimp only[dJ,negMulLog];ring
  have Q:∀ w∈W,(if p w=0 then 0 else p w*log (O w/p w))=
    dJ (p w)+p w*log (q (w.map l))+
     ∑ k∈dI L,(p w*log (G k (w.getD k d))- p w*log (y k (l (w.getD k d)))):=fun w o=>by
   split_ifs with hp0
   · simp only[hp0,gA,ly,gq,jq,sum_const_zero]
   · have n:0<p w:=ir (E w o) (Ne.symm hp0)
     have M:0<q (w.map l):=eO n (jJ (fun z C=>E z (eJ.mp C).1) (eJ.mpr ⟨o,rfl⟩))
     have F:∀ k,0<G k (w.getD k d):=fun k=>eO n (jJ (fun z C=>E z (eJ.mp C).1) (eJ.mpr ⟨o,rfl⟩))
     have D:∀ k,0<y k (l (w.getD k d)):=fun k=>eO n (jJ (fun z C=>E z (eJ.mp C).1) (eJ.mpr ⟨o,rfl⟩))
     have H:∀ k,e k (w.getD k d)=G k (w.getD k d)/y k (l (w.getD k d)):=fun k=>eX (D k).ne'
     have j:0<∏ k∈dI L,e k (w.getD k d):= prod_pos fun k _=>by rw[H k];exact gW (F k) (D k)
     dsimp only[O]
     rw[jj (iL M j).ne' n.ne',ji M.ne' j.ne',
      Real.log_prod fun k _=>by rw[H k];exact(gW (F k) (D k)).ne']
     simp_rw[H,jj (F _).ne' (D _).ne'];rw[mD,mul_add,gP];simp_rw[mD];dsimp only[dJ,negMulLog];ring
  rw[eS rfl Q,fM,fM];dsimp only[q];rw[I (γ:=e7 B) (List.map l),lX]
  have j:∀ k∈dI L,∑ w∈W,(p w*log (G k (w.getD k d))- p w*log (y k (l (w.getD k d))))=
    -((∑ a∈W.image (fun w=>w.getD k d),dJ (G k a))-
     (∑ b∈W.image (fun w=>l (w.getD k d)),dJ (y k b))):=fun k _=>by
   dsimp only[G,y];rw[iu,I (fun w=>w.getD k d),I (fun w=>l (w.getD k d))];ring
  rw[eS rfl j,kz];ring
 linarith only[P,J]
private lemma cG {a : Type*} [g3 a] [jh a] (w : e7 a) (j : ℤ) : IsClopen {x : ℤ → a | dX w x j} :=
  ⟨ao w j, am w j⟩
private lemma cH {b : Type*} [g3 b] [gM b]
 [OpensMeasurableSpace (ℤ → b)] {E : lP (ℤ → b)} (f : IsClopen E) :
 Continuous (fun p : iH (ℤ → b) => (p : g7 (ℤ → b)).real E) := by
 have a:Continuous (Set.indicator E (fun _:ℤ→b=>(1:ℝ))):=by
  rw[i2];intro x;by_cases e:x∈E
  · exact(iG.congr fun y d=>iD d _).continuousAt (f.isOpen.mem_nhds e)
  · exact(iG.congr fun y d=>go d _).continuousAt (f.isClosed.isOpen_compl.mem_nhds e)
 let g:jW (ℤ→b) ℝ:=
  ik ⟨_,a⟩ 2 fun x y=>by
   simp only[ContinuousMap.coe_mk,kp];by_cases e:x∈E<;>by_cases d:y∈E<;>simp[e,d]
 have c:∀ p:iH (ℤ→b),
   ∫ x,g x ∂(p:g7 (ℤ→b))=(p:g7 (ℤ→b)).real E:=fun p=>by
  change ∫ x,Set.indicator E (fun _=>(1:ℝ)) x ∂(p:g7 (ℤ→b))=_
  rw[integral_indicator f.isOpen.measurableSet,setIntegral_one_eq_measureReal]
 simpa only[c] using gg g
private lemma cI {X Y Z : Type*} [g3 Y] [g3 Z] {l : Filter X} {y : Y} {u : X → Y} {g : Y → Z}
 (a : MapClusterPt y l u) (b : ContinuousAt g y) : MapClusterPt (g y) l (g ∘ u) := by
 rw[mapClusterPt_iff_frequently] at a ⊢;intro U c;exact(a _ (b c)).mono fun _ h=>h
private lemma cJ {z : Type*} [gM z] {μ : g7 z} {F : ℕ → z → ℝ} {f : z → ℝ} (bound : z → ℝ)
 (g : ∀ n, lY (F n) μ) (c : gi bound μ) (k : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bound x)
 (j : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) gf (nhds (f x))) :
 Tendsto (fun n => ∫ x, F n x ∂μ) gf (nhds (∫ x, f x ∂μ)) := by
 have q:lY f μ:= aestronglyMeasurable_of_tendsto_ae gf g j
 have o:∀ᵐ x ∂μ,‖f x‖≤bound x:=(j.and (ae_all_iff.mpr k)).mono fun x ⟨G,s⟩=>le_of_tendsto' G.norm s
 have e:∀ n,gi (F n) μ:=fun n=>c.mono' (g n) (k n);have d:gi f μ:=c.mono' q o
 have a:∀ n,gi (fun x=>‖F n x-f x‖) μ:=fun n=>((e n).sub d).norm
 have b:∀ n,∀ᵐ x ∂μ,‖F n x-f x‖≤2*bound x:=fun n=>
  ((k n).and o).mono fun x ⟨C,D⟩=> (norm_sub_le _ _).trans (by linarith only[C,D])
 have m:gi (fun x=>2*bound x) μ:=c.const_mul 2
 have p:∀ᵐ x ∂μ,0≤bound x:=(k 0).mono fun x h=>(norm_nonneg _).trans h
 let J:ℕ→z→ic:=fun n x=>ofReal (2*bound x-‖F n x-f x‖)
 have t:ofReal (∫ x,(2*bound x) ∂μ)≤Filter.liminf
   (fun n=>ofReal (∫ x,(2*bound x) ∂μ-∫ x,‖F n x-f x‖ ∂μ)) gf:=by
  have v:∀ᵐ x ∂μ,ofReal (2*bound x)=Filter.liminf (fun n=>J n x) gf:=
   j.mono fun x G=>by
    have C:Tendsto (fun n=>‖F n x-f x‖) gf (nhds ‖f x-f x‖):=(G.sub ft).norm;rw[jq,norm_zero] at C
    have D:Tendsto (fun n=>2*bound x-‖F n x-f x‖) gf (nhds (2*bound x-0)):= ft.sub C;rw[mn] at D
    exact((ENNReal.continuous_ofReal.continuousAt.tendsto.comp D).liminf_eq).symm
  have u:∀ n,∫⁻ x,J n x ∂μ =
    ofReal (∫ x,(2*bound x) ∂μ-∫ x,‖F n x-f x‖ ∂μ):=fun n=>by
   rw[←integral_sub m (a n)]
   exact(ofReal_integral_eq_lintegral_ofReal
    (m.sub (a n)) ((b n).mono fun x h=>sub_nonneg.mpr h)).symm
  have s:0 ≤ᵐ[μ] fun x=>2*bound x:=p.mono fun x h=>fy ln h
  rw[ofReal_integral_eq_lintegral_ofReal m s,lintegral_congr_ae v]
  exact(lintegral_liminf_le' fun n=>
   (m.sub (a n)).aestronglyMeasurable.aemeasurable.ennreal_ofReal).trans_eq
   (Filter.liminf_congr (fc u))
 have y:0≤∫ x,(2*bound x) ∂μ:= integral_nonneg_of_ae (p.mono fun x h=>fy ln h)
 rw[Metric.tendsto_atTop];intro L B;by_cases A:∫ x,(2*bound x) ∂μ=0
 · refine⟨0,fun n _=>?_⟩
   have s:∫ x,‖F n x-f x‖ ∂μ=0:=fB ((integral_mono_ae (a n) m (b n)).trans_eq A)
    (integral_nonneg fun _=>norm_nonneg _)
   rw[dist_eq_norm,←integral_sub (e n) d];exact gE ((norm_integral_le_integral_norm _).trans_eq s) B
 · have H:0<∫ x,(2*bound x) ∂μ:=ir y (Ne.symm A);have E:=eO ((iU H).mpr (sub_lt_self _ B)) t
   obtain⟨N,I⟩:=js.mp (Filter.eventually_lt_of_lt_liminf E (by isBoundedDefault))
   refine⟨N,fun n K=>?_⟩
   have l:0<∫ x,(2*bound x) ∂μ-∫ x,‖F n x-f x‖ ∂μ:=by
    have:=I n K;by_contra s
    rw[ENNReal.ofReal_eq_zero.mpr (le_of_not_gt s)] at this;exact not_lt_bot this
   have w:∫ x,‖F n x-f x‖ ∂μ<L:=(by linarith only[(iU l).mp (I n K)])
   rw[dist_eq_norm,←integral_sub (e n) d];exact gE (norm_integral_le_integral_norm _) w
private lemma cK {b : Type*} [g3 b] [gM b] [OpensMeasurableSpace (ℤ → b)] {c : ℕ → iH (ℤ → b)}
 {a : iH (ℤ → b)} (d : MapClusterPt a gf c) {E : lP (ℤ → b)} (e : IsClopen E) :
 MapClusterPt ((a : g7 (ℤ → b)).real E) gf (fun n => (c n : g7 (ℤ → b)).real E) :=
  cI d (cH e).continuousAt
private lemma cL {x b : ℝ} {f : ℕ → ℝ}
 (h : MapClusterPt x gf f) (g : ∀ᶠ n in gf, f n ≤ b) : x ≤ b := by
 by_contra c
 have a:=(mapClusterPt_iff_frequently.mp h) (Set.Ioi b) (isOpen_Ioi.mem_nhds (lB c))
 rcases(a.and_eventually g).exists with⟨n,d,e⟩;exact not_lt.mpr e d
private lemma cN {a : Type*} [AddCommMonoid a] (n : ℕ) (f : ℕ → a) :
 ((List.range n).map f).sum = ∑ i ∈ dI n, f i := by
 induction n with
 | zero=>simp
 | succ k ih=>rw[jz,ig,List.sum_append,ih,gF];simp
private def cO {a : Type*} (S : fw (e7 a)) (m : ℕ)
 (h : ∀ u ∈ S, u.length = m) : fw {w : e7 a // w.length = m} :=
  let e : {u : e7 a // u ∈ S} ↪ {w : e7 a // w.length = m} :=
    ⟨fun u => ⟨u.1, h u.1 u.2⟩, fun _ _ b => f6 (Subtype.mk.inj b)⟩
  S.attach.map e
private lemma cP {b : Type*} {S : fw (e7 b)} {m : ℕ}
 {h : ∀ u ∈ S, u.length = m} {w : {w : e7 b // w.length = m}} : w ∈ cO S m h ↔ w.1 ∈ S := by
 unfold cO
 exact⟨fun a=>by rcases Finset.mem_map.mp a with⟨u,_,rfl⟩;exact u.2,
  fun a=>Finset.mem_map.mpr ⟨⟨w.1,a⟩,Finset.mem_attach _ _,f6 rfl⟩⟩
private lemma cQ {a b : Type*} [AddCommMonoid b] (S : fw (e7 a)) (m : ℕ)
 (h : ∀ u ∈ S, u.length = m) (f : e7 a → b) : ∑ w ∈ cO S m h, f w.1 = ∑ u ∈ S, f u := by
 simp only[cO,sum_map];exact mq S f
private lemma cR {x a : ℝ} {f : ℕ → ℝ}
 (h : MapClusterPt x gf f) (g : ∀ᶠ n in gf, a ≤ f n) : a ≤ x := by
 by_contra c
 have b:=(mapClusterPt_iff_frequently.mp h) (Set.Iio a) (isOpen_Iio.mem_nhds (lB c))
 rcases(b.and_eventually g).exists with⟨n,d,e⟩;exact not_lt.mpr e d
private lemma cS {a : Type*} [Countable a] [gM a] [gR a] {p q : g7 (ℤ → a)} [eY p] [eY q]
 (t : ∀ (k : ℕ) (w : e7 a), w.length = 2 * k + 1 →
 p {x : ℤ → a | dX w x (-(k : ℤ))} = q {x : ℤ → a | dX w x (-(k : ℤ))}) : p = q := by
 let C:lP (lP (ℤ→a)):=
  {E|∃(k:ℕ) (s:(j:Icc (-(k:ℤ)) (k:ℤ))→lP a),(∀ j,gI (s j))∧E={x:ℤ→a|∀ j,x j.1∈s j}}
 have v:IsPiSystem C:=by
  rintro _ ⟨b,s₁,hs₁,rfl⟩ _ ⟨c,s₂,hs₂,rfl⟩ _;let k:=max b c
  refine⟨k,fun j=> (if m:j.1∈Icc (-(b:ℤ)) (b:ℤ) then s₁ ⟨j.1,m⟩ else er)∩
   (if n:j.1∈Icc (-(c:ℤ)) (c:ℤ) then s₂ ⟨j.1,n⟩ else er),
   fun j=>MeasurableSet.inter (by split_ifs with m;exacts [hs₁ _,.univ])
    (by split_ifs with n;exacts [hs₂ _,.univ]),?_⟩
  ext x;simp only[Set.mem_inter_iff,fj];constructor
  · rintro⟨m,n⟩ ⟨j,e⟩
    exact⟨by split_ifs with g1;exacts [m ⟨j,g1⟩,trivial],
     by split_ifs with g2;exacts [n ⟨j,g2⟩,trivial]⟩
  · intro h;constructor
    · rintro⟨j,e⟩
      have l:j∈Icc (-(k:ℤ)) (k:ℤ):=(by have:=jo.mp e;exact jo.mpr ⟨by omega,by omega⟩)
      simpa only[e,↓reduceDIte] using(h ⟨j,l⟩).1
    · rintro⟨j,e⟩
      have l:j∈Icc (-(k:ℤ)) (k:ℤ):=(by have:=jo.mp e;exact jo.mpr ⟨by omega,by omega⟩)
      simpa only[e,↓reduceDIte] using(h ⟨j,l⟩).2
 have o:(MeasurableSpace.pi:gM (ℤ→a))=MeasurableSpace.generateFrom C:=by
  refine fB (fx fun j=>MeasurableSpace.comap_le_iff_le_map.mpr fun A l=>?_)
   (MeasurableSpace.generateFrom_le ?_)
  · let k:=j.natAbs;have e:j∈Icc (-(k:ℤ)) (k:ℤ):=jo.mpr ⟨by omega,by omega⟩
    refine MeasurableSpace.measurableSet_generateFrom ⟨k,fun i=>if i.1=j then A else er,
     fun i=>by dsimp only;split_ifs;exacts [l,jQ],?_⟩
    ext x;simp only[gS,fj]
    exact⟨fun b i=>by split_ifs with c;exacts [c▸b,trivial],
     fun b=>by simpa only[↓reduceIte] using b ⟨j,e⟩⟩
  · rintro _ ⟨k,s,hs,rfl⟩
    have:{x:ℤ→a|∀ j,x j.1∈s j}=⋂ j:Icc (-(k:ℤ)) (k:ℤ),(fun x:ℤ→a=>x j.1)⁻¹'s j:=by
     ext x;simp only[fj,jm,gS]
    rw[this];exact kG fun j=>(hs j).preimage (gl j.1)
 refine ext_of_generate_finite C o v (fun E z=>?_) (by rw[measure_univ,measure_univ])
 rcases z with⟨k,s,_,rfl⟩
 let f:lP {w:e7 a//w.length=2*k+1}:=
  {w|∀ j:Icc (-(k:ℤ)) (k:ℤ),
   w.1.get ⟨(j.1+(k:ℤ)).toNat,by
    have:=jo.mp j.2;rw[w.2];omega⟩∈s j}
 have:Countable {w:e7 a//w.length=2*k+1}:=Subtype.countable
 have:Countable f:=Subtype.countable
 have g:{x:ℤ→a|∀ j,x j.1∈s j}=⋃ w:f,{x:ℤ→a|dX w.1.1 x (-(k:ℤ))}:=by
  ext x;simp only[fj,iN];constructor
  · intro b;let w:{w:e7 a//w.length=2*k+1}:=⟨au x (-(k:ℤ)) (2*k+1),av _ _ _⟩
    refine⟨⟨w,fun j=>?_⟩,aw x (-(k:ℤ)) (2*k+1)⟩
    have e:=jo.mp j.2
    simp only[w,eC,a3,show -(k:ℤ)+(((j.1+(k:ℤ)).toNat:ℕ):ℤ)=j.1 by omega];exact b j
  · rintro⟨⟨w,b⟩,hocc⟩ j
    have e:=jo.mp j.2;have c:=hocc ⟨(j.1+(k:ℤ)).toNat,by rw[w.2];omega⟩
    rw[show -(k:ℤ)+(((j.1+(k:ℤ)).toNat:ℕ):ℤ)=j.1 by omega] at c;rw[c];exact b j
 have d:Pairwise (Function.onFun Disjoint fun w:f=> {x:ℤ→a|dX w.1.1 x (-(k:ℤ))}):=fun c b u=>
  ij.mpr fun x m n=>u (f6 (f6 (jF (c.1.2.trans b.1.2.symm) fun i e l=>
    (m ⟨i,e⟩).symm.trans (n ⟨i,l⟩))))
 have y:∀ w:f,gI {x:ℤ→a|dX w.1.1 x (-(k:ℤ))}:=fun w=>by
  have:{x:ℤ→a|dX w.1.1 x (-(k:ℤ))}=
    ⋂ i:Fin w.1.1.length,(fun x:ℤ→a=>x (-(k:ℤ)+(i.1:ℤ)))⁻¹'{w.1.1.get i}:=by
   ext x;simp only[fj,OccursAt,jm,gS,iM]
  rw[this];exact kG fun i=> (measurableSet_singleton _).preimage (gl _)
 rw[g,lx d y,lx d y];exact mt fun w=>t k w.1.1 w.1.2
private lemma cT {n L : ℕ} (N : 1 ≤ n) (E : 4 * n * n * n + 1 ≤ L)
 {a : ℕ → ℝ} {l : ℝ} (b : ∀ j < L, 0 ≤ a j) (g : ∑ j ∈ dI L, a j ≤ (L : ℝ) * l) :
 ∃ q ∈ dI n, ∑ j ∈ (eu (q * n) ((q + 1) * n) ∪
 eu (L - (q + 2) * n) (L - q * n)), a j ≤ 2 * (L : ℝ) * l / (n : ℝ) ∧
 L ≤ 2 * (L - (q + 1) * n - q * n) ∧ 2 * n * n * n ≤ L - (q + 1) * n - q * n ∧
 0 < L - (q + 1) * n - q * n := by
 have O:n*n≤n*n*n:=(by simpa only[g6,gY] using gm (n*n) N)
 have I:n≤n*n:=by simpa only[g6] using gm n N
 have F:n*n≤n*n*n:=by simpa only[gv] using jB (n*n) N
 have G:4*(n*n*n)+1≤L:=by simpa only[gY] using E
 have U:4*(n*n)+1≤L:=by omega
 have c:∀{q:ℕ},q<n→(q+1)*n≤n*n:=fun x=> gm n (j2 x)
 have z:∀{q:ℕ},q<n→(q+2)*n≤n*n+n:=fun {q} x=>by
  have:=c x;linarith only[this,show(q+2)*n=(q+1)*n+n by ring]
 let t:ℕ→fw ℕ:=fun q=> eu (q*n) ((q+1)*n)∪eu (L-(q+2)*n) (L-q*n)
 have P:∀ A B:fw ℕ,(∀ j∈A∪B,0≤a j)→
   ∑ j∈A∪B,a j≤(∑ j∈A,a j)+(∑ j∈B,a j):=fun A B d=>by
  have e:0≤∑ j∈A∩B,a j:= fK fun j k=>d j (gr B (mem_of_mem_inter_left k))
  linarith only[k3 (s₁:=A) (s₂:=B) (f:=a),e]
 have y:∀ q∈dI n,∑ j∈t q,a j ≤ (∑ j∈eu (q*n) ((q+1)*n),a j)+ (∑ j∈eu (L-(q+2)*n) (L-(q+1)*n),a j)+
   (∑ j∈eu (L-(q+1)*n) (L-q*n),a j):=fun q x=>by
  have K:=c (eN.mp x);have S:=z (eN.mp x);have H:q*n+n=(q+1)*n:=by ring
  have T:(q+1)*n+n=(q+2)*n:=by ring
  let e:=eu (q*n) ((q+1)*n);let o:=eu (L-(q+2)*n) (L-(q+1)*n);let m:=eu (L-(q+1)*n) (L-q*n)
  have d:∀ j∈e∪(o∪m),j<L:=fun j k=>by
   simp only[e,o,m,jZ,fP] at k;omega
  have w:t q⊆e∪(o∪m):=fun j k=>by
   simp only[t,e,o,m,jZ,fP] at k ⊢;omega
  refine(eQ w fun j k _=>b j (d j k)).trans ?_
  linarith only[P e (o∪m) fun j k=>b j (d j k),P o m fun j k=>b j (d j (gZ e k))]
 have J:∑ q∈dI n,∑ j∈eu (L-(q+1)*n) (L-q*n),a j ≤ (L:ℝ)*l:=by
  rw[←jc fun e _ d _ w=>iy.mpr fun j o m=>by
   rcases fP.mp o with⟨_,_⟩;rcases fP.mp m with⟨_,_⟩;rcases lt_or_gt_of_ne w with h|h
   · have:(e+1)*n≤d*n:=gm n (j2 h);omega
   · have:(d+1)*n≤e*n:=gm n (j2 h);omega]
  exact(eQ (fun j k=>by
   rcases eZ.mp k with⟨q,_,H⟩
   have:=fP.mp H;exact eN.mpr (by omega))
   (fun j k _=>b j (eN.mp k))).trans g
 have M:(∑ q∈dI n,∑ j∈eu (q*n) ((q+1)*n),a j)+ (∑ q∈dI n,∑ j∈eu (L-(q+2)*n) (L-(q+1)*n),a j)≤
   (L:ℝ)*l:=by
  rw[←jc fun e _ d _ w=>iy.mpr fun j o m=>by
   rcases fP.mp o with⟨_,_⟩;rcases fP.mp m with⟨_,_⟩;rcases lt_or_gt_of_ne w with h|h
   · have:(e+1)*n≤d*n:=gm n (j2 h);omega
   · have:(d+1)*n≤e*n:=gm n (j2 h);omega,
   ←jc fun e _ d _ w=>iy.mpr fun j o m=>by
   rcases fP.mp o with⟨_,_⟩;rcases fP.mp m with⟨_,_⟩;rcases lt_or_gt_of_ne w with h|h
   · have:=gm n (show e+2≤d+1 by omega);omega
   · have:=gm n (show d+2≤e+1 by omega);omega,
   ←lN (iy.mpr fun j o m=>by
    rcases eZ.mp o with⟨e,K,o⟩;rcases eZ.mp m with⟨d,H,m⟩
    have:=c (eN.mp K)
    have:(d+2)*n≤n*n+n:=by
     have:=c (eN.mp H)
     rw[show d+2=(d+1)+1 by omega,mE,g6];omega
    have S:=(fP.mp o).2;have T:=(fP.mp m).1;have V:(n+1)*n=n*n+n:=by ring
    omega)]
  exact(eQ (fun j k=>by
   simp only[jZ,eZ,eN,fP] at k ⊢;rcases k with⟨q,x,_,H⟩|⟨q,_,_,H⟩
   · have:=c x;omega
   · omega) (fun j k _=>b j (eN.mp k))).trans g
 have C:=e4 y;rw[fM,fM] at C;have u:∑ q∈dI n,∑ j∈t q,a j≤2*(L:ℝ)*l:=(by linarith only[C,M,J])
 obtain⟨q,p,D⟩:∃ q∈dI n,∑ j∈t q,a j≤2*(L:ℝ)*l/(n:ℝ):=by
  by_contra d
  have e:=sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) fun q x=>lB fun h=>d ⟨q,x,h⟩
  rw[f5,f9,fo,mul_div_cancel₀ _ (iZ.mpr (by omega))] at e;linarith only[e,u]
 have Q:=c (eN.mp p);have W:q*n+(q+1)*n≤2*(n*n):=by
  have K:=c (eN.mp p);have H:q*n≤(q+1)*n:=gm n (Nat.le_succ q);omega
 have R:4*(n*n*n)+1≤L:=G;have s:L-(q+1)*n-q*n=L-(q*n+(q+1)*n):=by omega
 have v:2*(n*n*n)+1≤L-(q+1)*n-q*n:=by rw[s];omega
 refine⟨q,p,D,?_,by simpa only[gY] using(Nat.le_succ _).trans v,by omega⟩
 rw[s];omega
private lemma cU {d : Type*} (U V : fw (e7 d)) (m : ℕ) (c : ∀ u ∈ U, u.length = m) (b : V ⊆ U)
 (g : e7 d → ℝ) (e : ∀ v, v ∉ V → g v = 0) : ∑ u ∈ cO U m c, g u.1 = ∑ v ∈ V, g v :=
  (cQ U m c g).trans (sum_subset b fun v _ a => e v a).symm
private lemma cV {c : Type*} (I : fw c) {L : ℝ}
 (d : 0 < L) (a : (I.card : ℝ) = L) (x : c → ℝ) (f : ∀ i ∈ I, 0 ≤ x i) :
 (∑ i ∈ I, dJ (x i)) / L ≤ dJ ((∑ i ∈ I, x i) / L) := by
 have b:∑ _∈I,(1/L)=1:=(by rw[f5,fo,a,mul_one_div,mA d.ne'])
 have g:=Real.strictConcaveOn_negMulLog.concaveOn.le_map_sum (t:=I) (w:=fun _=>1/L) (p:=x)
  (fun _ _=>(one_div_pos.mpr d).le) b (fun i e=>Set.mem_Ici.mpr (f i e))
 simpa only[jb,ku,lz] using g
private lemma cW {d : Type*} (a b c : e7 d) {k t : ℕ} (e : k = a.length + t) (ht : t < b.length) :
 (a ++ b ++ c)[k]'(by simp only [eK]; omega) = b[t] := by
 subst e;rw[eF (by rw[eK];omega),eH (Nat.le_add_right _ _)];simp only[jt]
private lemma cX {c : Type*} [DecidableEq c] (S : fw c) {a b : c} (e : a ∈ S) (d : b ∈ S) (v : ic) :
 v ≤ ∑ x ∈ S, ∑ y ∈ S, if a = x ∧ b = y then v else 0 := by
 refine iF ?_ (lU (f:=fun x=>∑ y∈S,if a=x∧b=y then v else 0) (fun _ _=>ke) e)
 refine iF ?_ (lU (f:=fun y=>if a=a∧b=y then v else 0) (fun _ _=>ke) d)
 rw[fp ⟨rfl,rfl⟩]
private lemma cY {c : Type*} [DecidableEq c] [gM c] [gR c] {L C x m : ℕ} (K : C < x) (U : x + m ≤ L)
 {W : fw (e7 c)} (H : ∀ w ∈ W, w.length = L) {I : e7 c → (ℤ → c)} (P : ∀ w ∈ W, dX w (I w) 0)
 {y : e7 c → ℝ} (o : ∀ w ∈ W, 0 ≤ y w) {n : g7 (ℤ → c)} (e : eY n) (d : ∀ {E : lP (ℤ → c)}, gI E →
 n.real E = (∑ k ∈ eu C x,
 ∑ w ∈ W, E.indicator (fun _ => y w) (dP^[k] (I w))) / ((x - C : ℕ) : ℝ)) : (∑ k ∈ eu C x,
 ∑ v ∈ W.image (fun w => (w.drop k).take m),
 dJ (∑ w ∈ W with (w.drop k).take m = v, y w)) / ((x - C : ℕ) : ℝ) ≤ (dW n m).toReal := by
 have:eY n:=e
 let s:fw ℕ:=eu C x;let B:ℕ:=x-C;have j:(0:ℝ)<(B:ℝ):=gB.mpr (Nat.sub_pos_of_lt K)
 have b:(s.card:ℝ)=(B:ℝ):=by simp only[s,mb,B]
 let M:fw (e7 c):=s.biUnion fun k=>W.image fun w=>(w.drop k).take m
 have G:∀ u∈M,u.length=m:=fun u V=>by
  rcases eZ.mp V with⟨k,A,q⟩;rcases ff.mp q with⟨w,f,rfl⟩
  have:=(fP.mp A).2
  rw[gk,jL,H w f];omega
 let J:fw {u:e7 c//u.length=m}:=cO M m G
 have a:∀ u:{u:e7 c//u.length=m},n.real (dG u.1)=
   (∑ k∈s,∑ w∈W with(w.drop k).take m=u.1,y w)/(B:ℝ):=fun u=>by
  rw[d (ar u.1)];congr 1
  refine eS rfl fun k A=>?_
  have X:k+m≤L:=by have:=(fP.mp A).2;omega
  rw[lO];refine eS rfl fun w f=>?_
  have q:dP^[k] (I w)∈dG u.1↔(w.drop k).take m=u.1:=by
   have Q:=H w f;have t:=P w f
   refine⟨fun D=>fa (by rw[gk,jL,Q,u.2];omega) fun i _ O=>?_,fun R ⟨i,T⟩=>?_⟩
   · rw[gh,g4];have F:=t ⟨k+i,by omega⟩;have S:=D ⟨i,O⟩;simp only[eP,aa,eC] at F S
     rw[←F,←S];congr 1;omega
   · have S:i<m:=by rwa[u.2] at T
     have F:=t ⟨k+i,by omega⟩;simp only[eP,aa,eC] at F ⊢
     have O:((w.drop k).take m)[i]'(by rw[R];exact T)=u.1[i]:=by simp only[R]
     rw[show(i:ℤ)+(k:ℤ)=((k+i:ℕ):ℤ) by omega,F,←O,gh,g4]
  by_cases D:dP^[k] (I w)∈dG u.1
  · rw[iD D,fp (q.mp D)]
  · rw[go D,eX fun h=>D (q.mpr h)]
 have N:∀ u∈J,(∑ k∈s,dJ (∑ w∈W with(w.drop k).take m=u.1,y w))/(B:ℝ)≤
   dJ (n.real (dG u.1)):=fun u _=>by
  rw[a u];exact cV s j b _ fun _ _=>fK fun w f=>o w (eJ.mp f).1
 have z:(∑ k∈s,∑ v∈W.image (fun w=>(w.drop k).take m),dJ (∑ w∈W with(w.drop k).take m=v,y w))/(B:ℝ)=
   ∑ u∈J,(∑ k∈s,dJ (∑ w∈W with(w.drop k).take m=u.1,y w))/(B:ℝ):=by
  rw[←lz,lX];congr 1;refine eS rfl fun k A=>?_
  let g:e7 c→ℝ:=fun v=>dJ (∑ w∈W with(w.drop k).take m=v,y w)
  have D:∀ v,v∉W.image (fun w=>(w.drop k).take m)→g v=0:=fun v q=>by
   have t:W.filter (fun w=>(w.drop k).take m=v)=∅:=
    eq_empty_of_forall_notMem fun w f=> q (ff.mpr ⟨w,(eJ.mp f).1,(eJ.mp f).2⟩)
   simp only[g,t,kA,gA]
  exact(cU M (W.image fun w=>(w.drop k).take m) m G (fun v t=>eZ.mpr ⟨k,A,t⟩) g D).symm
 have p:dW n m =∑ u∈J,ofReal (dJ (n.real (dG u.1))):=by
  dsimp only[dW,blockEntropy];refine lm fun u q=>?_
  have D:n.real (dG u.1)=0:=by
   rw[a u,div_eq_zero_iff];left
   refine ki fun k A=>ki fun w f=>False.elim (q (cP.mpr (eZ.mpr
     ⟨k,A,ff.mpr ⟨w,(eJ.mp f).1,(eJ.mp f).2⟩⟩)))
  simp only[D,gA,ka]
 have l:∀ u∈J,0≤dJ (n.real (dG u.1)):= fun _ _=>f3 fh gy;rw[p,←fF l,fk (fK l)]
 exact z.trans_le (e4 N)
private lemma cZ {T : Type*} [Countable T] [DecidableEq T] [gM T] [gR T]
 {φ : (ℤ → T) → ℝ} {d Zs c e : ℝ} (g2 : c = max 0 (log Zs))
 (C : 0 ≤ c) (H : 0 ≤ e) (N : ∀ x, φ x ≤ c) {n L q : ℕ} (hn : 1 ≤ n) (o : T)
 {W : fw (e7 T)} (c2 : ∀ w ∈ W, w.length = L) {pt : e7 T → (ℤ → T)} (hV : ∀ w ∈ W, dX w (pt w) 0)
 {J : e7 T → ℝ} (y : ∀ w ∈ W, 0 ≤ J w) (A : ∑ w ∈ W, J w = 1) (O : (L : ℝ) * d ≤
 (∑ w ∈ W, dJ (J w)) + ∑ j ∈ dI L, ∑ w ∈ W, J w * φ (dP^[j] (pt w))) (V : ∀ j < L,
 (∑ a ∈ W.image (fun w => w.getD j o), dJ (∑ w ∈ W with w.getD j o = a, J w)) +
 (∑ w ∈ W, J w * φ (dP^[j] (pt w))) ≤ log Zs)
 (e3 : ∑ j ∈ eu (q * n) ((q + 1) * n) ∪ eu (L - (q + 2) * n) (L - q * n),
 ((∑ a ∈ W.image (fun w => w.getD j o), dJ (∑ w ∈ W with w.getD j o = a, J w)) +
 (c - ∑ w ∈ W, J w * φ (dP^[j] (pt w)))) ≤ 2 * (L : ℝ) * e / (n : ℝ))
 (Q : L ≤ 2 * (L - (q + 1) * n - q * n) ∧
 2 * n * n * n ≤ L - (q + 1) * n - q * n ∧ 0 < L - (q + 1) * n - q * n)
 (fn : ((L - (L - (q + 1) * n - q * n) : ℕ) : ℝ) /
 ((L - (q + 1) * n - q * n : ℕ) : ℝ) ≤ 1 / (n : ℝ)) (S : eu (q * n) (L - (q + 1) * n) ⊆ dI L)
 {μ : g7 (ℤ → T)} (M : eY μ) (d2 : ∀ {E : lP (ℤ → T)}, gI E →
 μ.real E = (∑ k ∈ eu (q * n) (L - (q + 1) * n),
 ∑ w ∈ W, E.indicator (fun _ => J w) (dP^[k] (pt w))) / ((L - (q + 1) * n - q * n : ℕ) : ℝ))
 (Y : ∀ g : (ℤ → T) → ℝ, ∫ x, g x ∂μ = (∑ k ∈ eu (q * n) (L - (q + 1) * n),
 ∑ w ∈ W, J w * g (dP^[k] (pt w))) / ((L - (q + 1) * n - q * n : ℕ) : ℝ))
 (m : ℕ) (mP : 1 ≤ m) (h9 : m ≤ n) :
 (m : ℝ) * (d - (4 * (c + |d|) + 4 * e + 4 * (m : ℝ) * (e + c)) / (n : ℝ)) ≤
 (dW μ m).toReal + ∫ x, dH φ m x ∂μ := by
 have D:(0:ℝ)<(n:ℝ):=gB.mpr (by omega)
 let K:ℕ→ℝ:=fun j=> ∑ a∈W.image (fun w=>w.getD j o),dJ (∑ w∈W with w.getD j o=a,J w)
 let v:ℕ→ℝ:=fun j=>∑ w∈W,J w*φ (dP^[j] (pt w))
 have P:∀ j,0≤K j:=fun j=>fK fun _ _=>
  f3 (fK fun w U=>y w (eJ.mp U).1) ((eQ (jK _ _) fun w U _=>y w U).trans A.le)
 let m0:ℕ→ℝ:=fun j=>K j+(c-v j)
 let p:ℕ→fw ℕ:=fun r=> eu (r*n) ((r+1)*n)∪eu (L-(r+2)*n) (L-r*n);let z:ℕ:=q*n;let F:ℕ:=L-(q+1)*n
 let s:ℕ:=F-z;have hf:s≤L:=by omega
 have t:(0:ℝ)<(s:ℝ):=gB.mpr Q.2.2
 have I:(L:ℝ)/(s:ℝ)≤2:=(by rw[gQ t];exact_mod_cast Q.1);let B:fw ℕ:=eu z F
 have e1:B.card=s:=by simp only[B,mb,s]
 have:eY μ:=M
 have G:(0:ℝ)<(m:ℝ):=gB.mpr (by omega);have mY:m≤(q+1)*n:=h9.trans (Nat.le_mul_of_pos_left n (iS q))
 let Hm:ℕ→ℝ:=fun k=> ∑ u∈W.image (fun w=>(w.drop k).take m),dJ (∑ w∈W with(w.drop k).take m=u,J w)
 have hl:∀ k,0≤Hm k:=fun k=>fK fun _ _=>
  f3 (fK fun w U=>y w (eJ.mp U).1) ((eQ (jK _ _) fun w U _=>y w U).trans A.le)
 have hA:∀ r<m,
   let R:=(s-r)/m
   (∑ w∈W,dJ (J w))≤ (∑ j∈dI L\B,K j)+(∑ j∈p q,K j)+ ∑ i∈dI R,Hm (z+r+i*m):=by
  intro r hr R;let hP:fw ℕ:=(dI R).biUnion fun i=> eu (z+r+i*m) (z+r+(i+1)*m);let e0:fw ℕ:=dI L\hP
  let fs:e7 (e7 T→e7 T):=
   (e0.toList.map fun j w=>[w.getD j o])++ ((List.range R).map fun i w=>(w.drop (z+r+i*m)).take m)
  have cM:=cE fs W y A fun c1 Z hb fL ho=>by
   refine fa ((c2 c1 Z).trans (c2 hb fL).symm) fun j hs hD=>?_
   have hq:j<L:=by rwa[c2 c1 Z] at hs
   by_cases hM:j∈hP
   · rcases eZ.mp hM with⟨i,hi,h5⟩;have hR:i<R:=eN.mp hi;have hij:=fP.mp h5
     have he:=ho (fun w=>(w.drop (z+r+i*m)).take m)
      (List.mem_append_right _ (kn.mpr ⟨i,mi.mpr hR,rfl⟩))
     have mZ:j-(z+r+i*m)<m:=by
      have:(i+1)*m=i*m+m:=by ring
      omega
     have hc:=fD (fun l=>l.getD (j-(z+r+i*m)) o) he
     have fv:∀ w:e7 T,w.length=L →
       ((w.drop (z+r+i*m)).take m).getD (j-(z+r+i*m)) o =w.getD j o:=fun w mQ=>by
      have hS:j-(z+r+i*m)<((w.drop (z+r+i*m)).take m).length:=(by rw[gk,jL,mQ];omega)
      simp only[eD,eG hS,gh,g4,eG (by omega:j<w.length),show z+r+i*m+(j-(z+r+i*m))=j by omega]
     rw[fv c1 (c2 c1 Z),fv hb (c2 hb fL)] at hc;simpa only[eD,eG hs,eG hD,eT] using hc
   · have mR:j∈e0.toList:=Finset.mem_toList.mpr (f1.mpr ⟨eN.mpr hq,hM⟩)
     have he:=ho (fun w=>[w.getD j o]) (List.mem_append_left _ (kn.mpr ⟨j,mR,rfl⟩))
     simp only[List.cons.injEq,and_true,eD,eG hs,eG hD,eT] at he;exact he
  rw[ig,List.sum_append,ls,ls] at cM
  have hL:(e0.toList.map (fun j=>∑ b∈W.image (fun w=>[w.getD j o]),
    dJ (∑ w∈W with [w.getD j o]=b,J w))).sum=∑ j∈e0,K j:=by
   have hv:∀ j,(∑ b∈W.image (fun w=>[w.getD j o]),dJ (∑ w∈W with [w.getD j o]=b,J w))=K j:=fun j=>by
    have hB:W.image (fun w=>[w.getD j o])=(W.image fun w=>w.getD j o).image (fun a=>[a]):=by
     ext u;simp only[ff]
     exact⟨fun⟨w,U,he⟩=>⟨w.getD j o,⟨w,U,rfl⟩,he⟩,fun⟨a,⟨w,U,h0⟩,he⟩=>⟨w,U,h0▸he⟩⟩
    rw[hB,ja (f:=fun b:e7 T=>dJ (∑ w∈W with [w.getD j o]=b,J w)) fun _ _ _ _ h=>(List.cons.inj h).1]
    refine eS rfl fun a _=>fD dJ (eS (by
     ext w;simp only[eJ,List.cons.injEq,and_true]) fun _ _=>rfl)
   rw[kb fun j _=>hv j,Finset.sum_map_toList]
  have hH:((List.range R).map (fun i=>Hm (z+r+i*m))).sum =
    ∑ i∈dI R,Hm (z+r+i*m):=
   cN R fun i=>Hm (z+r+i*m)
  simp only[ju] at cM;rw[hL,hH] at cM
  have dq:e0⊆(dI L\B)∪p q:=fun j hj=>by
   rcases f1.mp hj with⟨hq,hI⟩;by_cases hp:j∈B
   · refine gZ _ ?_
     have h6:=(fP.mp hp).1;have h8:=(fP.mp hp).2;simp only[p,jZ,fP];by_cases cw:j<z+r
     · left
       have hU:(q+1)*n=q*n+n:=by ring
       exact⟨h6,by dsimp only[z] at cw;omega⟩
     · right
       have hge:R*m≤j-(z+r):=by
        by_contra mT
        have hi:(j-(z+r))/m<R:=(Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.lt_of_not_ge mT)
        apply hI;refine eZ.mpr ⟨(j-(z+r))/m,eN.mpr hi,fP.mpr ?_⟩
        have hz:=l1 (j-(z+r)) m;have ih:=mC (j-(z+r)) (by omega:0<m)
        have:((j-(z+r))/m+1)*m=(j-(z+r))/m*m+m:=by ring
        rw[kg m] at hz;omega
       have hC:s-r<(R+1)*m:=by
        dsimp only[R];have hz:=l1 (s-r) m;have ih:=mC (s-r) (by omega:0<m)
        have:(R+1)*m=R*m+m:=by ring
        dsimp only[R] at this;rw[kg m] at hz;omega
       have h7:s-r<R*m+m:=(by rwa[show(R+1)*m=R*m+m by ring] at hC)
       have mV:F<j+m:=by dsimp only[s] at h7;omega
       have h2n:(q+2)*n=(q+1)*n+n:=by ring
       have hU:(q+1)*n=q*n+n:=by ring
       dsimp only[F] at h8 mV;omega
   · exact gr _ (f1.mpr ⟨hq,hp⟩)
  have R:∑ j∈e0,K j≤(∑ j∈dI L\B,K j)+∑ j∈p q,K j:=by
   refine(eQ dq fun j _ _=>P j).trans ?_
   have hg:0≤∑ j∈(dI L\B)∩p q,K j:=fK fun j _=>P j
   linarith only[k3 (s₁:=dI L\B) (s₂:=p q) (f:=K),hg]
  linarith only[cM,R]
 have fu:∑ r∈dI m,∑ i∈dI ((s-r)/m),Hm (z+r+i*m)≤ ∑ k∈B,Hm k:=by
  have h1:(∑ r∈dI m,∑ i∈dI ((s-r)/m),Hm (z+r+i*m))=
    ∑ k∈((dI m).biUnion fun r=>(dI ((s-r)/m)).image fun i=>z+r+i*m),Hm k:=by
   rw[jc fun hE h1 hF h2 hZ=>iy.mpr fun k it mU=>by
    rcases ff.mp it with⟨Z,_,rfl⟩;rcases ff.mp mU with⟨R,_,he⟩;have mO:=eN.mp h1;have h4:=eN.mp h2
    have:(hE+Z*m) % m=(hF+R*m) % m:=by congr 1;omega
    rw[jR,jR,kL mO,kL h4] at this
    exact hZ this]
   exact eS rfl fun r _=>(ja fun Z _ R _ he=>
    Nat.eq_of_mul_eq_mul_right (by omega:0<m) (by omega)).symm
  rw[h1];refine eQ (fun k hk=>?_) (fun k _ _=>hl k)
  rcases eZ.mp hk with⟨r,hr,Z⟩;rcases ff.mp Z with⟨i,hi,rfl⟩;have hrm:=eN.mp hr;have hR:=eN.mp hi
  have R:(i+1)*m≤s-r:=(Nat.le_div_iff_mul_le (by omega:0<m)).mp (by omega:i+1≤(s-r)/m)
  have:(i+1)*m=i*m+m:=by ring
  exact fP.mpr ⟨by omega,by dsimp only[s] at R;omega⟩
 have ew:(∑ k∈B,Hm k)/(s:ℝ)≤(dW μ m).toReal:=
  cY (by dsimp only[z,F];omega) (by dsimp only[F];omega) c2 hV y M d2
 have gn:∑ j∈p q,K j≤2*(L:ℝ)*e/(n:ℝ):=
  (e4 fun j _=>by
   have:v j≤c:=(e4 fun w U=> eI (N _) (y w U)).trans (by rw[←iW,A,g6])
   linarith only[this]).trans e3
 have hm:(m:ℝ)*(d-4*(c+|d|)/(n:ℝ))-4*(m:ℝ)*e/(n:ℝ)≤ (dW μ m).toReal+(m:ℝ)*((∑ k∈B,v k)/(s:ℝ)):=by
  have Z:=e4 fun r hr=>hA r (eN.mp hr);simp only[fM,f5,f9,fo] at Z
  have hx:(m:ℝ)*((∑ w∈W,dJ (J w))+ ∑ j∈dI L,v j)≤ (m:ℝ)*(∑ j∈dI L\B,(K j+v j))+ (m:ℝ)*(∑ j∈p q,K j)+
    (∑ k∈B,Hm k)+(m:ℝ)*(∑ k∈B,v k):=by
   have R:∑ j∈dI L,v j=(∑ k∈B,v k)+∑ j∈dI L\B,v j:=(by rw[←lN disjoint_sdiff,lH S])
   rw[fM,R];linarith only[Z,fu]
  have hN:∑ k∈dI L\B,(K k+v k)≤((L-s:ℕ):ℝ)*c:=by
   have R:(dI L\B).card=L-s:=(by rw[card_sdiff,inter_eq_left.mpr S,f9,e1])
   calc
     ∑ k∈dI L\B,(K k+v k)
     ≤ ∑ _∈dI L\B,c:=e4 fun k hk=> (V k (eN.mp (sdiff_subset hk))).trans (g2▸fg _ _)
    _ =((L-s:ℕ):ℝ)*c:=by rw[f5,R,fo]
  have mS:(s:ℝ)*d-((L-s:ℕ):ℝ)*(c+|d|)≤ (L:ℝ)*d-∑ k∈dI L\B,(K k+v k):=by
   have k0:(L:ℝ)*d=(s:ℝ)*d+((L-s:ℕ):ℝ)*d:=(by rw[Nat.cast_sub hf];ring)
   have R:-(((L-s:ℕ):ℝ)*|d|)≤((L-s:ℕ):ℝ)*d:=(by rw[←mul_neg];exact eI (neg_abs_le d) (eU _))
   linarith only[hN,k0,R]
  have d1:=eI (mS.trans (sub_le_sub_right O _)) G.le;have R:(∑ j∈p q,K j)/(s:ℝ)≤4*e/(n:ℝ):=by
   refine(e9 gn t.le).trans ?_
   have ht:0≤e:=H;rw[mu,show 2*(L:ℝ)*e/(s:ℝ)= 2*((L:ℝ)/(s:ℝ))*e by ring]
   exact e9 (fJ (by linarith only[I]) ht) D.le
  have hK:((L-s:ℕ):ℝ)/(s:ℝ)*(c+|d|)≤4*(c+|d|)/(n:ℝ):=by
   have hg:0≤c+|d|:=ms C (lM _);refine(fJ fn hg).trans ?_
   rw[ku,jG D];linarith only[hg]
  have e2:(m:ℝ)*(d-((L-s:ℕ):ℝ)/(s:ℝ)*(c+|d|))≤ (m:ℝ)*((∑ j∈p q,K j)/(s:ℝ))+
    (∑ k∈B,Hm k)/(s:ℝ)+(m:ℝ)*((∑ k∈B,v k)/(s:ℝ)):=by
   have h2:(m:ℝ)*((s:ℝ)*d-((L-s:ℕ):ℝ)*(c+|d|))≤
     (m:ℝ)*(∑ j∈p q,K j)+(∑ k∈B,Hm k)+(m:ℝ)*(∑ k∈B,v k):=by
    linarith only[d1,hx]
   have hd:=(jG t).mpr h2
   exact(jD (by field_simp[t.ne'])).trans (hd.trans_eq (by field_simp[t.ne']))
  have mW:(m:ℝ)*((∑ j∈p q,K j)/(s:ℝ))≤4*(m:ℝ)*e/(n:ℝ):=(by refine(eI R G.le).trans_eq (by ring))
  have mX:=eI hK G.le
  linarith only[e2,mW,mX,ew,show(m:ℝ)*(d-4*(c+|d|)/(n:ℝ))= (m:ℝ)*d-(m:ℝ)*(4*(c+|d|)/(n:ℝ)) by ring,
   show(m:ℝ)*(d-((L-s:ℕ):ℝ)/(s:ℝ)*(c+|d|))=(m:ℝ)*d-(m:ℝ)*(((L-s:ℕ):ℝ)/(s:ℝ)*(c+|d|)) by ring]
 have X:(m:ℝ)*((∑ k∈B,v k)/(s:ℝ))-∫ x,dH φ m x ∂μ ≤ 4*(m:ℝ)*e/(n:ℝ)+(m:ℝ)*(m:ℝ)*c/(s:ℝ):=by
  rw[(Y _)];have R:∑ k∈B,∑ w∈W,J w*dH φ m (dP^[k] (pt w))=∑ u∈dI m,∑ k∈B,v (k+u):=by
   have h1:∀ k∈B,∑ w∈W,J w*dH φ m (dP^[k] (pt w))=
     ∑ u∈dI m,v (k+u):=fun k _=>by
    simp only[birkhoffSum,gP,v];rw[lX];refine eS rfl fun u _=>eS rfl fun w _=>?_
    rw[←i5,kl]
   rw[eS rfl h1,lX]
  change _-(∑ k∈B,∑ w∈W,J w*dH φ m (dP^[k] (pt w)))/(s:ℝ)≤_
  rw[R,←i3,←sub_div,show(m:ℝ)*∑ k∈B,v k=∑ _∈dI m,∑ k∈B,v k by
    rw[f5,f9,fo],←iu]
  have gw:∀ u∈dI m,(∑ k∈B,v k)-(∑ k∈B,v (k+u))≤
    (u:ℝ)*c+∑ j∈p q,(c-v j):=fun u hu=>by
   have hum:u<m:=eN.mp hu
   have hQ:(∑ k∈B,v k)-(∑ k∈B,v (k+u))=(∑ j∈eu z (z+u),v j)-(∑ j∈eu F (F+u),v j):=by
    have h1:(∑ k∈eu z F,v k)+∑ j∈eu F (F+u),v j =
      ∑ j∈eu z (F+u),v j:=
     Finset.sum_Ico_consecutive v (by omega) (by omega)
    have h2:(∑ j∈eu z (z+u),v j)+∑ j∈eu (z+u) (F+u),v j =
      ∑ j∈eu z (F+u),v j:=
     Finset.sum_Ico_consecutive v (by omega) (by omega)
    have Z:∑ k∈eu z F,v (k+u)=∑ j∈eu (z+u) (F+u),v j:=by
     exact(eS rfl fun k _=>fD v (kl k u)).trans (Finset.sum_Ico_add v z F u)
    dsimp only[B];linarith only[h1,h2,Z]
   rw[hQ];have cw:∑ j∈eu z (z+u),v j≤(u:ℝ)*c:=by
    calc
      ∑ j∈eu z (z+u),v j
      ≤ ∑ _∈eu z (z+u),c:=e4 fun j _=> (e4 fun w U=>eI (N _) (y w U)).trans (by rw[←iW,A,g6])
     _ =(u:ℝ)*c:=by simp only[f5,mb,add_tsub_cancel_left,fo]
   have Z:-(∑ j∈eu F (F+u),v j)≤∑ j∈p q,(c-v j):=by
    calc
      -(∑ j∈eu F (F+u),v j)
      =∑ j∈eu F (F+u),(-v j):=(kz _).symm
     _ ≤ ∑ j∈eu F (F+u),(c-v j):=e4 fun j _=>by
       linarith only[C]
     _ ≤ ∑ j∈p q,(c-v j):=eQ
       (fun j hj=>by
        have:=fP.mp hj
        simp only[p,jZ,fP];right
        have hq1:(q+2)*n=(q+1)*n+n:=by ring
        have hq2:(q+1)*n=q*n+n:=by ring
        dsimp only[F] at this;omega)
       (fun j _ _=>by
        have:v j≤c:=(e4 fun w U=> eI (N _) (y w U)).trans (by rw[←iW,A,g6])
        linarith only[this])
   linarith only[cw,Z]
  have Z:(∑ j∈p q,(c-v j))/(s:ℝ)≤4*e/(n:ℝ):=by
   have hT:∑ j∈p q,(c-v j)≤2*(L:ℝ)*e/(n:ℝ):=(e4 fun j _=>by linarith only[P j]).trans e3
   refine(e9 hT t.le).trans ?_
   have ht:0≤e:=H;rw[mu,show 2*(L:ℝ)*e/(s:ℝ)= 2*((L:ℝ)/(s:ℝ))*e by ring]
   exact e9 (fJ (by linarith only[I]) ht) D.le
  have hh:(∑ u∈dI m,((∑ k∈B,v k)-(∑ k∈B,v (k+u))))/(s:ℝ)≤ (m:ℝ)*(m:ℝ)*c/(s:ℝ)+(m:ℝ)*(4*e/(n:ℝ)):=by
   refine(e9 (e4 gw) t.le).trans ?_
   rw[fM,k2,f5,f9,fo,i3];refine kK (e9 ?_ t.le) (eI Z G.le)
   rw[←iW];refine fJ ?_ C
   calc
    ∑ u∈dI m,(u:ℝ)≤∑ _∈dI m,(m:ℝ):= e4 fun u hu=>by exact_mod_cast (eN.mp hu).le
    _ =(m:ℝ)*(m:ℝ):=by rw[f5,f9,fo]
  linarith only[hh,show(m:ℝ)*(4*e/(n:ℝ))=4*(m:ℝ)*e/(n:ℝ) by ring]
 have ha:(m:ℝ)*(m:ℝ)*c/(s:ℝ)≤(m:ℝ)*(m:ℝ)*c/(n:ℝ):=by
  refine gN (by positivity) D ?_
  have:n≤s:=(show n≤2*n*n*n by
  have h1:1≤n*n:=Nat.mul_pos (by omega) (by omega)
  nlinarith only[hn,h1]).trans Q.2.1
  exact_mod_cast this
 have:=H
 have:=C
 have hy:(1:ℝ)≤(m:ℝ):=by exact_mod_cast mP
 have an:4*(m:ℝ)*e/(n:ℝ)+4*(m:ℝ)*e/(n:ℝ)+ (m:ℝ)*(m:ℝ)*c/(n:ℝ)≤ (m:ℝ)*((4*e+4*(m:ℝ)*(e+c))/(n:ℝ)):=by
  rw[←k2,←k2,←i3];refine e9 ?_ D.le
  have U:(m:ℝ)*e≤(m:ℝ)*(m:ℝ)*e:=(by simpa only[g6,gY] using fJ hy (fy (eU m) H))
  have R:0≤(m:ℝ)*(m:ℝ)*c:= fy (fy (eU m) (eU m)) C;linarith only[U,R]
 have g1:(m:ℝ)*(d-(4*(c+|d|)+4*e + 4*(m:ℝ)*(e+c))/(n:ℝ))=
   (m:ℝ)*(d-4*(c+|d|)/(n:ℝ))- (m:ℝ)*((4*e+4*(m:ℝ)*(e+c))/(n:ℝ)):=by ring
 rw[g1];linarith only[hm,X,ha,an]
private lemma c0 {α : Type*} [Countable α] [Nonempty α]
    [gM α] [gR α]
    {Y : lP (ℤ → α)} (nd : ∀ x, x ∈ Y ↔ dP x ∈ Y)
    {y : (ℤ → α) → ℝ} {s : α → ℝ} {t : ℝ} (mW : 0 < t) (n9 : t < 1)
    (ho : ∀ x, y x ≤ s (x 0))
    (hs : Summable (fun a : α => exp (s a)))
    (h4 : Summable (fun a : α => exp (t * s a)))
    {c : ℝ} (m9 : ((c : ℝ) : fW) < dT Y y) (n : ℕ) (hn : 1 ≤ n) :
    let Zs := ∑' a : α, exp (s a)
    let Zt := ∑' a : α, exp (t * s a)
    let d := max 0 (log Zs)
    let fv := max 0 ((max 0 (log Zt) - t * c) / (1 - t)) +
      max 0 (d + (max 0 (log Zt) - c) / (1 - t))
    ∃ (C : g7 (ℤ → α)),
      eY C ∧
      C Yᶜ = 0 ∧
      (∀ j : ℤ, ∃ B : fw α, C {x : ℤ → α | x j ∉ B} = 0) ∧
      (∀ E : lP (ℤ → α), gI E →
        |C.real (dP ⁻¹' E) - C.real E| ≤ 2 / (n : ℝ)) ∧
      (∀ A : fw α,
        C.real {x : ℤ → α | x 0 ∉ A} * (-log (∑' a : {a : α // a ∉ A},
            exp (t * s a.1))) ≤
          log 2 + max 0 (log Zt) + (1 - t) * d - c +
            4 * (d + |c|) / (n : ℝ)) ∧
      gi y C ∧
      (∀ m : ℕ, gi (dH y m) C) ∧
      ∫ x, (log Zs - y x) ∂C ≤
        log Zs + (max 0 (log Zt) - c + 4 * (d + |c|) / (n : ℝ)) / (1 - t) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ n →
        (m : ℝ) * (c - (4 * (d + |c|) + 4 * fv + 4 * (m : ℝ) * (fv + d)) / (n : ℝ)) ≤
          (dW C m).toReal + ∫ x, dH y m x ∂C) := by
 intro Zs Zt d fv;have hZs:0<Zs:=(cy hs).1;have n1:0<Zt:=(cy h4).1
 have ht:∀ x,y x≤log Zs:=fun x=> (ho x).trans ((cy hs).2 (x 0))
 have e1:∀ x,y x≤d:=fun x=>(ht x).trans (fg _ _);have h0:0<1-t:=by linarith only[n9]
 classical
 have hh:(0:ℝ)<(n:ℝ):=gB.mpr (by omega);obtain⟨e⟩:=‹Nonempty α›
 have nc:=jV (hu:=by isBoundedDefault) m9
 obtain⟨L,k0,it⟩:∃ L≥4*n*n*n+1,
   ((c:ℝ):fW)<ec (dY Y y L) L:=
  (nc.and_eventually (eV (4*n*n*n+1))).exists.imp fun _ ⟨h1,h2⟩=>⟨h2,h1⟩
 have no:0<L:=by omega
 have gw:dY Y y L≠0:=fun h=>by
  simp only[erealLogDiv,h,↓reduceIte,not_lt_bot] at it
 have K:dY Y y L≠⊤:= fR fz (aW Y ho hs L)
 simp only[erealLogDiv,gw,K,↓reduceIte,iA,lt_div_iff₀ (gB.mpr no:(0:ℝ)<(L:ℝ))] at it
 have h5:ofReal (exp (c*(L:ℝ)))<dY Y y L:=by
  rw[←hY K];exact(iU (im gw K)).mpr ((km (im gw K)).mp it)
 obtain⟨hN,hi⟩:∃ hN:fw {w:e7 α//w.length=L},ofReal (exp (c*(L:ℝ)))<∑ w∈hN,dU Y y w.1:=by
  have l:HasSum (fun w:{w:e7 α//w.length=L}=>dU Y y w.1) (dY Y y L):=ENNReal.summable.hasSum
  rw[HasSum,SummationFilter.unconditional_filter] at l;exact((gH.mp l).1 _ h5).exists
 let H:=hN.filter fun w=>0<dU Y y w.1;have hA:∑ w∈H,dU Y y w.1=∑ w∈hN,dU Y y w.1:=by
  refine sum_subset (jK _ _) fun w l G=>?_
  simp only[H,eJ,l,true_and,not_lt,nonpos_iff_eq_zero] at G;exact G
 rw[←hA] at hi
 have nx:H.Nonempty:=hO fun he=>by
  simp only[he,kA,not_lt_zero] at hi
 let c2:ℝ:=(log ((∑ w∈H,dU Y y w.1).toReal)-c*(L:ℝ))/2;have hB:∑ w∈H,dU Y y w.1≠⊤:= fR K (kS H)
 have fL:0<(∑ w∈H,dU Y y w.1).toReal:= im (pos_of_gt hi).ne' hB;have m5:0<c2:=by
  have:exp (c*(L:ℝ))<(∑ w∈H,dU Y y w.1).toReal:=by
   have:=ENNReal.toReal_strict_mono hB hi
   rwa[fk (eE _).le] at this
  have hD:=(km fL).mpr this;dsimp only[c2];linarith only[hD]
 have m1:∀ w:{w:e7 α//w.length=L},w∈H → ∃ x∈Y,dX w.1 x 0 ∧ dU Y y w.1≤ofReal (exp (c2+dH y L x)):=by
  intro w l;have nr:0<dU Y y w.1:=(eJ.mp l).2
  have ns:dU Y y w.1≠⊤:= fR hB (jJ (f:=fun u:{w:e7 α//w.length=L}=>dU Y y u.1) (fun _ _=>ke) l)
  have nl:ofReal (exp (-c2))*dU Y y w.1<dU Y y w.1:=by
   nth_rw 2 [←g6 (dU Y y w.1)]
   exact(ENNReal.mul_lt_mul_iff_left nr.ne' ns).mpr (k7▸(iU fr).mpr (gO.mpr (by linarith only[m5])))
  dsimp only[dU,wordWeight] at nl;simp only[lt_iSup_iff] at nl;rcases nl with⟨x,hx,G,nN⟩
  rw[w.2] at nN;refine⟨x,hx,G,?_⟩
  calc
    dU Y y w.1
    = ofReal (exp c2)*(ofReal (exp (-c2))*dU Y y w.1):=by
     rw[←gY,←fl (eE _).le,←fN,add_neg_cancel,iI,k7,g6]
   _ ≤ ofReal (exp c2)*ofReal (exp (dH y L x)):=
     mul_le_mul_right (by simpa only[wordWeight,w.2] using nN.le) _
   _ = ofReal (exp (c2+dH y L x)):=by rw[←fl (eE _).le,←fN]
 let W:fw (e7 α):=H.image Subtype.val
 have X:∀ w∈W,w.length=L:=fun w l=>by
  dsimp only[W] at l;rcases ff.mp l with⟨u,_,rfl⟩;exact u.2
 have hF:W.Nonempty:=nx.image Subtype.val
 have mO:∃ Q:e7 α→(ℤ→α),∀ w∈W,Q w∈Y∧dX w (Q w) 0 ∧ dU Y y w≤ofReal (exp (c2+dH y L (Q w))):=by
  classical
  refine⟨fun w=>if h:∃ x∈Y,dX w x 0 ∧ dU Y y w≤ofReal (exp (c2+dH y L x))
   then fH h else fun _=>e,fun w l=>?_⟩
  dsimp only[W] at l;rcases ff.mp l with⟨u,hu,rfl⟩;have nC:=m1 u hu;simpa only[me nC] using fS nC
 rcases mO with⟨Q,e3⟩;let Z:ℝ:=∑ w∈W,exp (dH y L (Q w));have d2:0<Z:=k5 (fun _ _=>eE _) hF
 have hZ:(L:ℝ)*c≤log Z:=by
  have h1:∑ u∈H,dU Y y u.1≤ofReal (exp c2*Z):=by
   have nz:∑ w∈W,dU Y y w=∑ u∈H,dU Y y u.1:= ja (s:=H) fun _ _ _ _ h=>f6 h
   rw[←nz,gP,fF fun _ _=> fy (eE _).le (eE _).le];refine e4 fun w l=>?_
   simpa only[fN] using(e3 w l).2.2
  have h2:(∑ u∈H,dU Y y u.1).toReal≤exp c2*Z:=by
   have:=ga fz h1
   rwa[fk (iL (eE _) d2).le] at this
  have hD:=ie fL h2;rw[ji (eE _).ne' d2.ne',gp] at hD
  change log (∑ u∈H,dU Y y u.1).toReal ≤ (log (∑ u∈H,dU Y y u.1).toReal-c*(L:ℝ))/2+log Z at hD
  have mY:0<log (∑ u∈H,dU Y y u.1).toReal-c*(L:ℝ):=by
   have:0<2*c2:=iL two_pos m5;dsimp only[c2] at this;linarith only[this]
  linarith only[hD,mY,kg c (L:ℝ)]
 let T:e7 α→ℝ:=fun w=>exp (dH y L (Q w))/Z;have o:∀ w∈W,0≤T w:=fun _ _=>gx (eE _).le d2.le
 have F:∑ w∈W,T w=1:=by simp only[T,←lz];exact mA d2.ne'
 have fn:(∑ w∈W,dJ (T w))+ (∑ w∈W,T w*dH y L (Q w))=log Z:=by
  rw[←fM]
  have nn:∀ w∈W,dJ (T w)+T w*dH y L (Q w)=
    T w*log Z:=fun w _=>by
   have hp:0<T w:=gW (eE _) d2;dsimp only[dJ,negMulLog]
   have hD:log (T w)=dH y L (Q w)-log Z:=(by dsimp only[T];rw[jj (eE _).ne' d2.ne',gp]);rw[hD];ring
  rw[eS rfl nn,←iW,F,g6]
 let Hj:ℕ→ℝ:=fun j=> ∑ a∈W.image (fun w=>w.getD j e),dJ (∑ w∈W with w.getD j e=a,T w)
 let Ej:ℕ→ℝ:=fun j=>∑ w∈W,T w*y (dP^[j] (Q w))
 have m3:∀ j,0≤Hj j:=fun j=>fK fun a _=>
  f3 (fK fun w l=>o w (eJ.mp l).1) ((eQ (jK _ _) fun w l _=>o w l).trans F.le)
 have hv:∑ j∈dI L,Ej j=∑ w∈W,T w*dH y L (Q w):=by dsimp only[Ej,dH,birkhoffSum];simp_rw[gP];exact lX
 have e0:∀ j<L,Hj j+Ej j≤log Zs:=by
  intro j hj;let S:=W.image fun w=>w.getD j e;let pj:α→ℝ:=fun a=>∑ w∈W with w.getD j e=a,T w
  have fu:∑ a∈S,pj a=1:=by
   rw[←F];exact fq (s:=W) (t:=S) (g:=fun w=>w.getD j e) (fun _ h=>fC (fun w=>w.getD j e) h) T
  have hf:Ej j≤∑ a∈S,pj a*s a:=by
   dsimp only[Ej,pj];simp_rw[iW];rw[←fq (fun _ h=>fC (fun w=>w.getD j e) h)]
   refine e4 fun a _=>e4 fun w l=>eI ?_
    (o w (eJ.mp l).1)
   have G:=(e3 w (eJ.mp l).1).2.1 ⟨j,by rw[X w (eJ.mp l).1];exact hj⟩;simp only[eP,eC] at G
   have hl:w.getD j e=(dP^[j] (Q w)) 0:=by
    simp only[aa,eP,G,eD,eG (by rw[X w (eJ.mp l).1];exact hj),eT]
   rw[←(eJ.mp l).2,hl];exact ho _
  have g2:=cB S (p:=pj) (s:=s) (fun _ _=>fK fun w l=>o w (eJ.mp l).1) fu;rw[fM] at g2
  have nI:∑ a∈S,exp (s a)≤Zs:=hs.sum_le_tsum S fun _ _=>(eE _).le;have h9:S.Nonempty:=hF.image _
  exact(gU hf (Hj j)).trans (g2.trans (ie (k5 (fun _ _=>eE _) h9) nI))
 have ew:∀ j<L,Hj j+t*Ej j≤log Zt:=by
  intro j hj;let S:=W.image fun w=>w.getD j e;let pj:α→ℝ:=fun a=>∑ w∈W with w.getD j e=a,T w
  have fu:∑ a∈S,pj a=1:=by
   rw[←F];exact fq (s:=W) (t:=S) (g:=fun w=>w.getD j e) (fun _ h=>fC (fun w=>w.getD j e) h) T
  have hf:t*Ej j≤∑ a∈S,pj a*(t*s a):=by
   dsimp only[Ej,pj];rw[gP];simp_rw[iW];rw[←fq (fun _ h=>fC (fun w=>w.getD j e) h)]
   refine e4 fun a _=>e4 fun w l=>?_
   have G:=(e3 w (eJ.mp l).1).2.1 ⟨j,by rw[X w (eJ.mp l).1];exact hj⟩;simp only[eP,eC] at G
   have hl:w.getD j e=(dP^[j] (Q w)) 0:=by
    simp only[aa,eP,G,eD,eG (by rw[X w (eJ.mp l).1];exact hj),eT]
   have nU:y (dP^[j] (Q w))≤s a:=by rw[←(eJ.mp l).2,hl];exact ho _
   have:=eI nU (fy (o w (eJ.mp l).1) mW.le)
   linarith only[this,show T w*t*y (dP^[j] (Q w))= t*(T w*y (dP^[j] (Q w))) by ring,
    show T w*t*s a=T w*(t*s a) by ring]
  have g2:=cB S (p:=pj) (s:=fun a=>t*s a) (fun _ _=>fK fun w l=>o w (eJ.mp l).1) fu;rw[fM] at g2
  exact(gU hf (Hj j)).trans
   (g2.trans (ie (k5 (fun _ _=>eE _) (hF.image _)) (h4.sum_le_tsum S fun _ _=>(eE _).le)))
 have e2:(L:ℝ)*c≤∑ j∈dI L,(Hj j+Ej j):=by
  rw[fM,hv];have hq:∑ w∈W,dJ (T w)≤∑ j∈dI L,Hj j:=by
   let fs:e7 (e7 α→α):=(List.range L).map fun j w=>w.getD j e
   have h1:=cE fs W o F fun m6 hT nO nf nw=>by
    refine fa ((X m6 hT).trans (X nO nf).symm) fun j nE nZ=>?_
    have nT:j<L:=by rwa[X m6 hT] at nE
    have:=nw (fun w=>w.getD j e) (kn.mpr ⟨j,mi.mpr nT,rfl⟩)
    simpa only[eD,eG nE,eG nZ,eT] using this
   simpa only[fs,ls,ju,cN] using h1
  linarith only[hZ,fn,hq]
 let mP:ℕ→ℝ:=fun j=>Hj j+(d-Ej j)
 have hP:∀ j<L,0≤mP j:=fun j _=>ms (m3 j) (by
  have:Ej j≤d:=by
   calc
    Ej j≤∑ w∈W,T w*d:=e4 fun w l=> eI (e1 _) (o w l)
    _ = d:=by rw[←iW,F,g6]
  linarith only[this])
 have hI:∑ j∈dI L,mP j≤(L:ℝ)*fv:=by
  have hH:(1-t)*(∑ j∈dI L,(-Ej j))≤ (L:ℝ)*(max 0 (log Zt)-c):=by
   have hg:∑ j∈dI L,(Hj j+t*Ej j)≤(L:ℝ)*max 0 (log Zt):=by
    calc
      ∑ j∈dI L,(Hj j+t*Ej j)
      ≤ ∑ _∈dI L,max 0 (log Zt):=e4 fun j hj=> (ew j (eN.mp hj)).trans (fg _ _)
     _ =(L:ℝ)*max 0 (log Zt):=by rw[f5,f9,fo]
   have nj:(∑ j∈dI L,(Hj j+t*Ej j))-(∑ j∈dI L,(Hj j+Ej j))=(1-t)*∑ j∈dI L,(-Ej j):=by
    rw[fM,fM,←gP,kz];ring
   linarith only[hg,e2,nj]
  have ob:∑ j∈dI L,(d-Ej j)≤ (L:ℝ)*max 0 (d+(max 0 (log Zt)-c)/(1-t)):=by
   have h1:∑ j∈dI L,(-Ej j)≤(L:ℝ)*((max 0 (log Zt)-c)/(1-t)):=by
    rw[←i3];exact(g9 h0).mpr (by linarith only[hH])
   have h2:∑ j∈dI L,(d-Ej j)=(L:ℝ)*d+∑ j∈dI L,(-Ej j):=(by simp only[sub_eq_add_neg,fM,f5,f9,fo])
   have h3:(L:ℝ)*(d+(max 0 (log Zt)-c)/(1-t))≤
     (L:ℝ)*max 0 (d+(max 0 (log Zt)-c)/(1-t)):=
    eI (fg _ _) (eU L)
   linarith only[h1,h2,h3]
  have nW:∑ j∈dI L,Hj j ≤ (L:ℝ)*max 0 ((max 0 (log Zt)-t*c)/(1-t)):=by
   have hg:∑ j∈dI L,(Hj j+t*Ej j)≤(L:ℝ)*max 0 (log Zt):=by
    calc
      ∑ j∈dI L,(Hj j+t*Ej j)
      ≤ ∑ _∈dI L,max 0 (log Zt):=e4 fun j hj=> (ew j (eN.mp hj)).trans (fg _ _)
     _ =(L:ℝ)*max 0 (log Zt):=by rw[f5,f9,fo]
   have nk:(1-t)*∑ j∈dI L,Hj j =(∑ j∈dI L,(Hj j+t*Ej j))-t*(∑ j∈dI L,(Hj j+Ej j)):=by
    rw[fM,fM,←gP];ring
   have m0:=eI e2 mW.le;have hL:∑ j∈dI L,Hj j≤(L:ℝ)*((max 0 (log Zt)-t*c)/(1-t)):=by
    rw[←i3];refine(g9 h0).mpr ?_
    linarith only[hg,nk,m0]
   exact hL.trans (eI (fg _ _) (eU L))
  dsimp only[mP,fv];rw[fM,mul_add];linarith only[nW,ob]
 let oe:ℕ→fw ℕ:=fun q=> eu (q*n) ((q+1)*n)∪eu (L-(q+2)*n) (L-q*n)
 obtain⟨q,m2,m8,R⟩:= cT hn k0 hP hI;have n3:q<n:=eN.mp m2;let aq:ℕ:=q*n;let bq:ℕ:=L-(q+1)*n
 let V:ℕ:=bq-aq;have mR:V≤L:=by omega
 have D:(0:ℝ)<(V:ℝ):=gB.mpr R.2.2
 have nt:(L:ℝ)/(V:ℝ)≤2:=(by rw[gQ D];exact_mod_cast R.1);have hm:((L-V:ℕ):ℝ)/(V:ℝ)≤1/(n:ℝ):=by
  have h1:n*(L-V)≤V:=by
   have:L-V≤2*n*n:=by
    have n7:(q+1)*n≤n*n:=gm n (j2 n3);have h2a:q*n≤n*n:=(gm n (Nat.le_succ q)).trans n7
    have h3a:n*n≤n*n*n:=by simpa only[gv] using jB (n*n) hn
    have h4a:q*n+(q+1)*n≤L:=by
     have:4*(n*n*n)+1≤L:=by simpa only[gY] using k0
     omega
    have nX:L-V=q*n+(q+1)*n:=by dsimp only[V,bq,aq];omega
    rw[nX,gY];omega
   calc
    n*(L-V)≤n*(2*n*n):=jB n this
    _ = 2*n*n*n:=by ring
    _ ≤ V:=R.2.1
  rw[div_le_div_iff₀ D hh,g6]
  have:((L-V:ℕ):ℝ)*(n:ℝ)=((n*(L-V):ℕ):ℝ):=by push_cast;ring
  rw[this];exact_mod_cast h1
 let Iq:fw ℕ:=eu aq bq;have cw:Iq.card=V:=by simp only[Iq,mb,V]
 have N:Iq⊆dI L:=fun k hk=>eN.mpr (by
  have:=fP.mp hk;omega)
 let ν:g7 (ℤ→α):=∑ w∈W,ofReal (T w) • Measure.dirac (Q w)
 let I:ℕ→g7 (ℤ→α):=fun k=>Measure.map (dP^[k]) ν;let C:g7 (ℤ→α):=((V:ic)⁻¹) • ∑ k∈Iq,I k
 have M:∀ k,Measurable (dP^[k]:(ℤ→α)→(ℤ→α)):=fun k=> (ac (α:=α)).iterate k
 have nu:eY ν:=⟨by
  simp only[ν,gG,iE,jp _ .univ,Set.indicator_univ,Pi.one_apply,jb,gv,←fF o,F,k7]⟩
 have ni:∀ k,eY (I k):=fun k=> ⟨by rw[fY (M k) jQ,kE,measure_univ]⟩
 have O:eY C:=⟨by
  simp only[C,iE,gG,measure_univ,f5,cw,fo,gv,jb]
  exact ENNReal.inv_mul_cancel (iZ.mpr R.2.2.ne') (ENNReal.natCast_ne_top V)⟩
 have c1:∀(k:ℕ){E:lP (ℤ→α)},gI E →
   (I k).real E=∑ w∈W with dP^[k] (Q w)∈E,T w:=fun k E hE=>by
  have nY:(I k) E=ofReal (∑ w∈W with dP^[k] (Q w)∈E,T w):=by
   rw[fY (M k) hE];simp only[ν,gG,iE,jp _ (hE.preimage (M k)),jb]
   have e3:∀ w∈W,ofReal (T w)*(dP^[k]⁻¹'E).indicator 1 (Q w)=
     if dP^[k] (Q w)∈E then ofReal (T w) else 0:=fun w _=>by
    by_cases h:dP^[k] (Q w)∈E
    · rw[fp h,iD (gS.mpr h),Pi.one_apply,gv]
    · rw[eX h,go (show Q w∉dP^[k]⁻¹'E from h),kx]
   rw[eS rfl e3]
   rw[lO,fF fun w l=>by
    split_ifs;exacts [o w l,f7]]
   exact eS rfl fun w _=>by split_ifs<;>simp only[ka]
  rw[gL,nY,fk (fK fun w l=>o w (eJ.mp l).1)]
 have P:∀{E:lP (ℤ→α)},gI E →
   C.real E=(∑ k∈Iq,(I k).real E)/(V:ℝ):=fun {E} hE=>by
  simp only[gL,C,iE,gG,jb,ENNReal.toReal_mul,ENNReal.toReal_inv,iK,div_eq_inv_mul]
  rw[ENNReal.toReal_sum fun k _=>iQ (I k) E]
 have J:∀{g:(ℤ→α)→ℝ},gi g C∧∫ x,g x ∂C=(∑ k∈Iq,∑ w∈W,T w*g (dP^[k] (Q w)))/(V:ℝ):=by
  intro g
  have m4:∀ x:ℤ→α,gi g (Measure.dirac x):=fun x=>
   integrable_dirac (by simp only[enorm_eq_nnnorm,ENNReal.coe_lt_top])
  have mT:∀ k,I k =
    ∑ w∈W,ofReal (T w) • Measure.dirac (dP^[k] (Q w)):=fun k=>
   Measure.ext fun E hE=>by
    rw[fY (M k) hE,gG];simp only[gG,iE,jp _ hE,jp _ (hE.preimage (M k))]
    exact eS rfl fun w _=>by
     by_cases h:dP^[k] (Q w)∈E
     · simp[iD h,iD (show Q w∈dP^[k]⁻¹'E from h)]
     · simp[go h,go (show Q w∉dP^[k]⁻¹'E from h)]
  have d1:∀ k,gi g (I k)∧
    ∫ x,g x ∂(I k)=∑ w∈W,T w*g (dP^[k] (Q w)):=fun k=>by
   have nA:=mT k;rw[nA];refine⟨integrable_finsetSum_measure.mpr fun w _=>(m4 _).smul_measure fz,?_⟩
   rw[integral_finsetSum_measure fun w _=>(m4 _).smul_measure fz];refine eS rfl fun w l=>?_
   rw[integral_smul_measure,integral_dirac,fk (o w l),jb]
  refine⟨(integrable_finsetSum_measure.mpr fun k _=>(d1 k).1).smul_measure
    (ENNReal.inv_ne_top.mpr (iZ.mpr R.2.2.ne')),?_⟩
  rw[integral_smul_measure,integral_finsetSum_measure fun k _=>(d1 k).1,
   ENNReal.toReal_inv,iK,div_eq_inv_mul,jb]
  congr 1;exact eS rfl fun k _=>(d1 k).2
 have hS:C Yᶜ=0:=by
  simp only[C,iE,gG,jb];suffices ∀ k∈Iq,I k Yᶜ=0 by simp only[ki this,kx]
  have hV:∀ r:ℕ,∀ w∈W,dP^[r] (Q w)∈Y:=fun r=>by
   induction r with
   | zero=>exact fun w l=>(e3 w l).1
   | succ r ih=>exact fun w l=>by rw[Function.iterate_succ_apply'];exact(nd _).mp (ih w l)
  intro k _;let U:lP (ℤ→α):=(⋃ w∈W,({dP^[k] (Q w)}:lP (ℤ→α)))ᶜ
  have nD:gI U:=((W.finite_toSet.biUnion fun w _=>Set.finite_singleton _).measurableSet).compl
  have hq:Yᶜ⊆U:=fun z hz hU=>by
   simp only[iN,iM] at hU;rcases hU with⟨w,l,rfl⟩;exact hz (hV k w l)
  refine jw hq ?_
  rw[fY (M k) nD];simp only[ν,gG,iE,jb,jp _ (nD.preimage (M k))]
  exact ki fun w l=>by
   rw[go (show Q w∉dP^[k]⁻¹'U from fun hc=>hc (kw l rfl)),kx]
 have h7:∀ j:ℤ,∃ B:fw α,C {x:ℤ→α|x j∉B}=0:=fun j=>by
  let B:fw α:=Iq.biUnion fun k=>W.image fun w=>(dP^[k] (Q w)) j;refine⟨B,?_⟩
  have nP:gI {x:ℤ→α|x j∉B}:=((B.finite_toSet.measurableSet).compl).preimage (gl j)
  simp only[C,iE,gG,jb];suffices ∀ k∈Iq,I k {x:ℤ→α|x j∉B}=0 by simp only[ki this,kx]
  intro k hk;rw[fY (M k) nP];simp only[ν,gG,iE,jb,jp _ (nP.preimage (M k))];refine ki fun w l=>?_
  have hV:(dP^[k] (Q w)) j∈B:= eZ.mpr ⟨k,hk,fC (fun u:e7 α=>(dP^[k] (Q u)) j) l⟩
  have n2:Q w∉dP^[k]⁻¹'{x:ℤ→α|x j∉B}:=fun h=>h hV;rw[go n2,kx]
 have mV:∀ E:lP (ℤ→α),gI E →
   |C.real (dP⁻¹'E)-C.real E|≤2/(n:ℝ):=fun E hE=>by
  rw[P (hE.preimage ac),P hE,←sub_div,abs_div,abs_of_pos D]
  have n5:∀ k,(I k).real (dP⁻¹'E)=(I (k+1)).real E:=fun k=>by
   simp only[gL,I,←fY ac hE,jX ac (M k),←i4]
  simp_rw[n5];have n0:aq<bq:=by omega
  have nR:(∑ k∈eu aq bq,(I (k+1)).real E)-
    (∑ k∈eu aq bq,(I k).real E)=(I bq).real E-(I aq).real E:=by
   obtain⟨r,hr⟩:∃ r,bq=aq+(r+1):=⟨bq-aq-1,by omega⟩;rw[hr];clear hr n0;induction r with
   | zero=>simp only[Nat.reduceAdd,Nat.Ico_succ_singleton,jl]
   | succ r ih=>
    rw[show aq+(r+1+1)=(aq+(r+1))+1 by omega,
     Finset.sum_Ico_succ_top (by omega),Finset.sum_Ico_succ_top (by omega)]
    linarith only[ih]
  change |(∑ k∈eu aq bq,(I (k+1)).real E)- (∑ k∈eu aq bq,(I k).real E)|/(V:ℝ)≤_;rw[nR]
  have h1:|(I bq).real E-(I aq).real E|≤2:=by
   have oc:0≤(I aq).real E:=fh;have hb0:0≤(I bq).real E:=fh;have oa:(I aq).real E≤1:=gy
   have nS:(I bq).real E≤1:=gy;rw[l4];constructor<;>linarith only[oc,hb0,oa,nS]
  refine(e9 h1 D.le).trans (gN (by norm_num) hh ?_)
  have:n≤V:=(show n≤2*n*n*n by
   have h1:1≤n*n:=Nat.mul_pos (by omega) (by omega)
   nlinarith only[hn,h1]).trans R.2.1
  exact_mod_cast this
 have hQ:c-4*(d+|c|)/(n:ℝ)≤ (∑ k∈Iq,(Hj k+Ej k))/(V:ℝ):=by
  have nQ:∑ k∈dI L\Iq,(Hj k+Ej k)≤((L-V:ℕ):ℝ)*d:=by
   have nb:(dI L\Iq).card=L-V:=(by rw[card_sdiff,inter_eq_left.mpr N,f9,cw])
   calc
     ∑ k∈dI L\Iq,(Hj k+Ej k)
     ≤ ∑ _∈dI L\Iq,d:=e4 fun k hk=> (e0 k (eN.mp (sdiff_subset hk))).trans (fg _ _)
    _ =((L-V:ℕ):ℝ)*d:=by rw[f5,nb,fo]
  have mX:∑ k∈dI L,(Hj k+Ej k)=(∑ k∈Iq,(Hj k+Ej k))+(∑ k∈dI L\Iq,(Hj k+Ej k)):=by
   rw[←lN disjoint_sdiff,lH N]
  have n8:(V:ℝ)*c-((L-V:ℕ):ℝ)*(d+|c|)≤ ∑ k∈Iq,(Hj k+Ej k):=by
   have n4:(L:ℝ)*c=(V:ℝ)*c+((L-V:ℕ):ℝ)*c:=(by rw[Nat.cast_sub mR];ring)
   have nJ:-(((L-V:ℕ):ℝ)*|c|)≤((L-V:ℕ):ℝ)*c:=(by rw[←mul_neg];exact eI (neg_abs_le c) (eU _))
   linarith only[e2,mX,nQ,n4,nJ]
  have hL:=(jG D).mpr n8;rw[sub_div,lw _ D.ne',mul_div_right_comm] at hL
  have nL:((L-V:ℕ):ℝ)/(V:ℝ)*(d+|c|)≤4*(d+|c|)/(n:ℝ):=by
   have nG:0≤d+|c|:=ms (fm _ _) (lM _);refine(fJ hm nG).trans ?_
   rw[ku,jG hh];linarith only[nG]
  linarith only[hL,nL]
 have an:∀ a:α,C.real (dG [a])=
   (∑ k∈Iq,∑ w∈W with w.getD k e=a,T w)/(V:ℝ):=fun a=>by
  have nv:gI (dG [a]):=ar [a];rw[P nv];congr 1;refine eS rfl fun k hk=>?_
  have g1:k<L:=eN.mp (N hk)
  rw[c1 k nv];refine eS (by
   ext w;simp only[eJ];refine and_congr_right fun l=>?_
   have G:=(e3 w l).2.1 ⟨k,by rw[X w l];exact g1⟩
   simp only[cylinder,fj,OccursAt,List.length_singleton,kq,Fin.val_zero,fQ,gq,aa,eC,eR] at G ⊢
   have hl:w.getD k e=w[k]'(by rw[X w l];exact g1):=(by rw[eD,eG (by rw[X w l];exact g1),eT])
   rw[G,hl]) fun _ _=>rfl
 let v:fw α:=Iq.biUnion fun k=>W.image fun w=>w.getD k e;have dq:∑ a∈v,C.real (dG [a])=1:=by
  simp_rw[an];rw[←lz,lX]
  have:∀ k∈Iq,∑ a∈v,(∑ w∈W with w.getD k e=a,T w)=1:=fun k hk=>by
   rw[←F];exact fq (s:=W) (t:=v) (g:=fun w=>w.getD k e)
    (fun w l=>eZ.mpr ⟨k,hk,fC (fun u:e7 α=>u.getD k e) l⟩) T
  rw[eS rfl this,f5,cw,fo,gv,mA D.ne']
 have hR:(∑ k∈Iq,Hj k)/(V:ℝ)≤∑ a∈v,dJ (C.real (dG [a])):=by
  have nq:∀ a∈v,(∑ k∈Iq,dJ (∑ w∈W with w.getD k e=a,T w))/
    (V:ℝ)≤dJ (C.real (dG [a])):=fun a _=>by
   rw[an a];exact cV Iq D (by exact_mod_cast cw) _ fun _ _=>fK fun w l=>o w (eJ.mp l).1
  refine iF (jD ?_) (e4 nq)
  rw[←lz,lX];congr 1;refine eS rfl fun k hk=>?_
  refine sum_subset (fun a ha=>eZ.mpr ⟨k,hk,ha⟩) fun a _ nV=>?_
  have n6:W.filter (fun w=>w.getD k e=a)=∅:=
   eq_empty_of_forall_notMem fun w l=> nV (ff.mpr ⟨w,(eJ.mp l).1,(eJ.mp l).2⟩)
  simp only[n6,kA,gA]
 have hK:∫ x,y x ∂C=(∑ k∈Iq,Ej k)/(V:ℝ):=J.2
 have cM:c-4*(d+|c|)/(n:ℝ)≤ (∑ a∈v,dJ (C.real (dG [a])))+∫ x,y x ∂C:=by
  rw[hK];have:=hQ;rw[fM,k2] at this;linarith only[this,hR]
 have hd:∫ x,y x ∂C≤∑ a∈v,C.real (dG [a])*s a:=by
  rw[hK];simp_rw[an,jT];rw[←lz];refine e9 ?_ D.le
  have ny:(∑ a∈v,(∑ k∈Iq,∑ w∈W with w.getD k e=a,T w)*s a)=
    ∑ k∈Iq,∑ a∈v,(∑ w∈W with w.getD k e=a,T w)*s a:=by
   simp_rw[iW];exact lX
  rw[ny];refine e4 fun k hk=>?_
  have g1:k<L:=eN.mp (N hk);dsimp only[Ej]
  rw[←fq (s:=W) (t:=v) (g:=fun w=>w.getD k e)
   (fun w l=>eZ.mpr ⟨k,hk,fC (fun u:e7 α=>u.getD k e) l⟩)]
  refine e4 fun a _=>?_;rw[iW];refine e4 fun w l=>eI ?_ (o w (eJ.mp l).1)
  have G:=(e3 w (eJ.mp l).1).2.1 ⟨k,by rw[X w (eJ.mp l).1];exact g1⟩;simp only[eP,eC] at G
  have hl:w.getD k e=(dP^[k] (Q w)) 0:=by
   simp only[aa,eP,G,eD,eG (by rw[X w (eJ.mp l).1];exact g1),eT]
  rw[←(eJ.mp l).2,hl];exact ho _
 have hM:(∑ a∈v,dJ (C.real (dG [a])))+t*∫ x,y x ∂C ≤ max 0 (log Zt):=by
  have g2:=cB v (p:=fun a=>C.real (dG [a])) (s:=fun a=>t*s a) (fun _ _=>fh) dq;rw[fM] at g2
  have h9:v.Nonempty:=hO fun he=>by simp[he] at dq
  have ng:t*∫ x,y x ∂C≤∑ a∈v,C.real (dG [a])*(t*s a):=by
   have:=eI hd mW.le
   rw[gP] at this;exact this.trans (jD (eS rfl fun a _=>by ring))
  exact((gU ng _).trans g2).trans
   ((ie (k5 (fun _ _=>eE _) h9) (h4.sum_le_tsum v fun _ _=>(eE _).le)).trans (fg _ _))
 have mZ:∫ x,(log Zs-y x) ∂C ≤ log Zs+(max 0 (log Zt)-c+4*(d+|c|)/(n:ℝ))/(1-t):=by
  have hq:∫ x,(log Zs-y x) ∂C=log Zs-∫ x,y x ∂C:=by
   have:eY C:=O
   rw[integral_sub (g0 _) J.1,integral_const,probReal_univ,one_smul]
  rw[hq]
  have nH:-∫ x,y x ∂C ≤ (max 0 (log Zt)-c+4*(d+|c|)/(n:ℝ))/(1-t):=by rw[g9 h0];linarith only[hM,cM]
  linarith only[nH]
 have hC:∀ A:fw α,
   C.real {x:ℤ→α|x 0∉A}*(-log (∑' a:{a:α//a∉A},exp (t*s a.1)))≤
    log 2+max 0 (log Zt)+(1-t)*d-c + 4*(d+|c|)/(n:ℝ):=fun A=>by
  let δ:ℝ:=∑' a:{a:α//a∉A},exp (t*s a.1)
  have hy:Summable (fun a:{a:α//a∉A}=>exp (t*s a.1)):= h4.subtype _
  have mQ:C.real {x:ℤ→α|x 0∉A}=∑ a∈v\A,C.real (dG [a]):=by
   have nK:gI {x:ℤ→α|x 0∉A}:=(A.finite_toSet.measurableSet.compl).preimage (gl 0)
   rw[P nK];simp_rw[an];rw[←lz];congr 1
   rw[lX];refine eS rfl fun k hk=>?_
   have g1:k<L:=eN.mp (N hk);rw[c1 k nK,←jc fun og _ oh _ mS=>iy.mpr fun w h1 h2=> mS ((eJ.mp
    h1).2.symm.trans (eJ.mp h2).2)];congr 1;ext w;simp only[eJ,eZ,f1];constructor
   · rintro⟨l,m7⟩
     have G:=(e3 w l).2.1 ⟨k,by rw[X w l];exact g1⟩;simp only[fj,aa,eP,eC] at m7 G
     have hl:w.getD k e=(Q w) (k:ℤ):=(by rw[G,eD,eG (by rw[X w l];exact g1),eT])
     exact⟨w.getD k e,⟨eZ.mpr ⟨k,hk,fC (fun u:e7 α=>u.getD k e) l⟩,hl.symm▸m7⟩,l,rfl⟩
   · rintro⟨a,⟨_,nF⟩,l,hwa⟩
     have G:=(e3 w l).2.1 ⟨k,by rw[X w l];exact g1⟩;simp only[fj,aa,eP,eC] at G ⊢;refine⟨l,?_⟩
     rw[G];rw[←hwa,eD,eG (by rw[X w l];exact g1),eT] at nF;exact nF
  rw[mQ];by_cases mS:(v\A).Nonempty
  · rcases mS with⟨b,hb⟩;have od:b∉A:=(f1.mp hb).2
    have mU:0<δ:=eO (eE (t*s b)) (hy.le_tsum ⟨b,od⟩ fun _ _=>(eE _).le)
    have np:∑ a∈v\A,exp (t*s a)≤δ:=by
     let nM:{x:α//x∈v\A} ↪ {a:α//a∉A}:=⟨fun x=>⟨x.1,(f1.mp x.2).2⟩,fun _ _ h=>f6 (Subtype.mk.inj h)⟩
     let nh:fw {a:α//a∉A}:=(v\A).attach.map nM;have nB:∑ x∈nh,exp (t*s x.1)=∑ a∈v\A,exp (t*s a):=by
      simp only[nh,sum_map];exact mq (v\A) fun a=>exp (t*s a)
     rw[←nB];exact hy.sum_le_tsum nh fun _ _=>(eE _).le
    have nm:=cC v A (p:=fun a=>C.real (dG [a])) (s:=fun a=>t*s a) (fun _ _=>fh) dq n1 mU
     (h4.sum_le_tsum v fun _ _=>(eE _).le) np
    have ng:t*∫ x,y x ∂C≤∑ a∈v,C.real (dG [a])*(t*s a):=by
     have:=eI hd mW.le;rw[gP] at this;exact this.trans (jD (eS rfl fun _ _=>by ring))
    have gn:∫ x,y x ∂C≤d:=by
     have:eY C:=O
     calc
      ∫ x,y x ∂C≤∫ _,d ∂C:=integral_mono J.1 (g0 _) e1
      _ = d:=by rw[integral_const,probReal_univ,one_smul]
    rw[fM] at nm
    have h6:(1-t)*∫ x,y x ∂C≤(1-t)*d:= eI gn h0.le;dsimp only[δ] at nm;linarith only[nm,ng,cM,h6]
  · rw[Finset.not_nonempty_iff_eq_empty.mp mS,kA,ly];have g2:=hM;have gn:∫ x,y x ∂C≤d:=by
     have:eY C:=O
     calc
      ∫ x,y x ∂C≤∫ _,d ∂C:=integral_mono J.1 (g0 _) e1
      _ = d:=by rw[integral_const,probReal_univ,one_smul]
    have h6:(1-t)*∫ x,y x ∂C≤(1-t)*d:= eI gn h0.le;have na:(0:ℝ)<log 2:=Real.log_pos (by norm_num)
    linarith only[g2,cM,h6,na]
 have h8:∀ m:ℕ,1≤m→m≤n →
   (m:ℝ)*(c-(4*(d+|c|)+4*fv+4*(m:ℝ)*(fv+d))/(n:ℝ))≤ (dW C m).toReal+∫ x,dH y m x ∂C:=
  cZ rfl (fm _ _) (ms (fm _ _) (fm _ _)) e1 hn e X (fun w l=>(e3 w l).2.1) o F
   (by linarith only[hZ,fn,hv]) e0 m8 R hm N
   O (fun {E} hE=>by
    rw[P hE];congr 1;refine eS rfl fun k _=>?_
    rw[c1 k hE,lO];refine eS rfl fun w _=>?_
    by_cases hc:dP^[k] (Q w)∈E
    · rw[fp hc,iD hc]
    · rw[eX hc,go hc])
   (fun _=>J.2)
 exact⟨C,O,hS,h7,mV,hC,J.1,fun _=>J.1,mZ,h8⟩
private def c3 {α : Type*} [DecidableEq α] (A : fw α) : ℕ → fw (e7 α)
  | 0 => {[]}
  | m + 1 => (c3 A m).biUnion fun u => A.image fun a => u ++ [a]
private lemma c4 {c : Type*} [DecidableEq c] (A : fw c) :
 ∀ (m : ℕ) (w : e7 c), w ∈ c3 A m ↔ w.length = m ∧ ∀ a ∈ w, a ∈ A
  | 0, w => by
    simp only[c3,j7,List.length_eq_zero_iff];exact⟨fun h=>⟨h,by simp[h]⟩,fun h=>h.1⟩
  | m + 1, w => by
    simp only[c3,eZ,ff];refine⟨?_,?_⟩
    · rintro⟨u,hu,a,ha,rfl⟩;rcases(c4 A m u).mp hu with⟨hl,hall⟩
      refine⟨by simp[hl],fun b d=>?_⟩
      rcases l2.mp d with hbu|hba
      · exact hall b hbu
      · exact(lf.mp hba)▸ha
    · rintro⟨hl,hall⟩;have hne:w≠[]:=fd (by omega)
      exact⟨w.dropLast,(c4 A m _).mpr ⟨by simp[hl],fun b d=>hall b (List.dropLast_subset w d)⟩,
        w.getLast hne,hall _ (List.getLast_mem hne),jy hne⟩
private lemma c5 {e : Type*} [DecidableEq e] {s : e → ℝ}
 (R : Summable (fun a : e => exp (s a))) (A : fw e) {m : ℕ} (U : 1 ≤ m)
 (S : fw {w : e7 e // w.length = m}) : (∑ w ∈ S with w.1 ∉ c3 A m, exp ((w.1.map s).sum)) ≤
 (m : ℝ) * (∑' a : e, exp (s a)) ^ (m - 1) * (∑' a : {a : e // a ∉ A}, exp (s a.1)) := by
 let Z:ℝ:=∑' a:e,exp (s a);let y:ℝ:=∑' a:{a:e//a∉A},exp (s a.1);have Q:0≤Z:=jH fun _=>(eE _).le
 have T:0≤y:=jH fun _=>(eE _).le;let B:fw e:=A∪S.biUnion fun w=>w.1.toFinset
 have D:∑ a∈B,exp (s a)≤Z:=R.sum_le_tsum B fun _ _=>(eE _).le;have p:∑ a∈B\A,exp (s a)≤y:=by
  let d:{x:e//x∈B\A} ↪ {a:e//a∉A}:=⟨fun x=>⟨x.1,(f1.mp x.2).2⟩,fun _ _ h=>f6 (Subtype.mk.inj h)⟩
  let c:fw {a:e//a∉A}:=(B\A).attach.map d
  have:∑ x∈c,exp (s x.1)=∑ a∈B\A,exp (s a):=by
   simp only[c,sum_map];exact mq (B\A) fun a=>exp (s a)
  rw[←this];exact(R.subtype _).sum_le_tsum c fun _ _=>(eE _).le
 have H:∀ k:ℕ,∑ u∈c3 B k,exp ((u.map s).sum)=(∑ a∈B,exp (s a))^k:=by
  intro k;induction k with
  | zero=>simp[c3]
  | succ k ih=>
   simp only[c3]
   rw[jc fun E _ C _ q=>iy.mpr fun z I J=>by
    rcases ff.mp I with⟨_,_,rfl⟩;rcases ff.mp J with⟨_,_,j⟩
    exact q (ia j.symm rfl)]
   have n:∀ u∈c3 B k,
     ∑ z∈B.image (fun a=>u++[a]),exp ((z.map s).sum)=
      exp ((u.map s).sum)*∑ a∈B,exp (s a):=fun u _=>by
    rw[lJ (fun _ _ _ _ j=>j6 (jv j)),gP];exact eS rfl fun a _=>by simp[fN]
   rw[eS rfl n,←iW,ih,gz]
 have G:∀ k:ℕ,1≤k → ∑ u∈(c3 B k)\(c3 A k),exp ((u.map s).sum)≤ (k:ℝ)*Z^(k-1)*y:=by
  intro k hk;induction k with
  | zero=>omega
  | succ k ih=>
   cases k with
   | zero=>
    have l:(c3 B 1)\(c3 A 1)=(B\A).image (fun a=>[a]):=by
     ext u;simp only[f1,c4,ff];constructor
     · rintro⟨⟨t,v⟩,hnA⟩
       cases u with
       | nil=>simp at t
       | cons a tl=>
        have d:tl=[]:=jn (by simpa using t);subst d
        exact⟨a,⟨v a mj,fun P=>hnA ⟨rfl,fun b c=>by
         exact(lf.mp c)▸P⟩⟩,rfl⟩
     · rintro⟨a,⟨t,v⟩,rfl⟩
       exact⟨⟨rfl,fun b c=>(lf.mp c)▸t⟩,fun⟨_,h⟩=>v (h a mj)⟩
    rw[l,ja fun _ _ _ _ h=>(List.cons.inj h).1]
    simpa only[mh,List.sum_singleton,eP,iR,fO,kf,g6] using p
   | succ r=>
    let d:=((c3 B (r+1))\(c3 A (r+1))).biUnion fun u=> B.image fun a=>u++[a]
    let c:=(c3 B (r+1)).biUnion fun u=>(B\A).image fun a=>u++[a]
    have K:(c3 B (r+2))\(c3 A (r+2))⊆d∪c:=by
     intro w M;rcases f1.mp M with⟨F,o⟩;rw[c3] at F;simp only[eZ,ff] at F;rcases F with⟨u,L,a,t,rfl⟩
     by_cases v:a∈A
     · refine gr _ (eZ.mpr ⟨u,f1.mpr ⟨L,fun N=>o ?_⟩,ff.mpr ⟨a,t,rfl⟩⟩)
       exact eZ.mpr ⟨u,N,ff.mpr ⟨a,v,rfl⟩⟩
     · exact gZ _ (eZ.mpr ⟨u,L,ff.mpr ⟨a,f1.mpr ⟨t,v⟩,rfl⟩⟩)
    have L:∑ w∈d,exp ((w.map s).sum)≤ (((r+1:ℕ):ℝ)*Z^r*y)*Z:=by
     rw[jc fun E _ C _ q=>iy.mpr fun z I J=>by
      rcases ff.mp I with⟨_,_,rfl⟩;rcases ff.mp J with⟨_,_,j⟩
      exact q (ia j.symm rfl)]
     have n:∀ u:e7 e,∑ z∈B.image (fun a=>u++[a]),exp ((z.map s).sum)=
       exp ((u.map s).sum)*∑ a∈B,exp (s a):=fun u=>by
      rw[lJ (fun _ _ _ _ j=>j6 (jv j)),gP];exact eS rfl fun a _=>by simp[fN]
     simp_rw[n];rw[←iW]
     exact mG (by simpa only[gK] using ih (by omega)) D (fK fun _ _=>(eE _).le) (by positivity)
    have F:∑ w∈c,exp ((w.map s).sum)≤Z^(r+1)*y:=by
     rw[jc fun E _ C _ q=>iy.mpr fun z I J=>by
      rcases ff.mp I with⟨_,_,rfl⟩;rcases ff.mp J with⟨_,_,j⟩
      exact q (ia j.symm rfl)]
     have n:∀ u:e7 e,
       ∑ z∈(B\A).image (fun a=>u++[a]),exp ((z.map s).sum)=
        exp ((u.map s).sum)*∑ a∈B\A,exp (s a):=fun u=>by
      rw[lJ (fun _ _ _ _ j=>j6 (jv j)),gP];exact eS rfl fun a _=>by simp[fN]
     simp_rw[n];rw[←iW,H (r+1)]
     exact mG (hG (fK fun _ _=>(eE _).le) D _) p (fK fun _ _=>(eE _).le) (iq Q _)
    refine(eQ K fun _ _ _=>(eE _).le).trans ?_
    have v:∑ w∈d∪c,exp ((w.map s).sum)≤ (∑ w∈d,exp ((w.map s).sum))+∑ w∈c,exp ((w.map s).sum):=by
     rw[←k3];have t:0≤∑ u∈d∩c,exp ((u.map s).sum):= fK fun _ _=>(eE _).le;linarith only[t]
    simp only[gK]
    have t:(((r+1:ℕ):ℝ)*Z^r*y)*Z+Z^(r+1)*y =((r+2:ℕ):ℝ)*Z^(r+1)*y:=by rw[gz Z r];push_cast;ring
    linarith only[v,L,F,t]
 have l:(∑ w∈S with w.1∉c3 A m,exp ((w.1.map s).sum))=
   ∑ u∈(S.filter fun w=>w.1∉c3 A m).image Subtype.val,exp ((u.map s).sum):=
  (ja (f:=fun u:e7 e=>exp ((u.map s).sum)) (s:=S.filter fun w=>w.1∉c3 A m) (g:=Subtype.val)
   fun _ _ _ _ h=>f6 h).symm
 rw[l];refine(eQ (fun u V=>?_) (fun _ _ _=>(eE _).le)).trans (G m U)
 rcases ff.mp V with⟨w,M,rfl⟩;rcases eJ.mp M with⟨O,o⟩
 exact f1.mpr ⟨(c4 B m w.1).mpr ⟨w.2,fun a P=>gZ _ (eZ.mpr ⟨w,O,kF.mpr P⟩)⟩,o⟩
/-- Universal countable-alphabet upper variational principle and existence of invariant equilibrium
states: for every forbidden-word presentation `F` of a nonempty set `X ⊆ ℤ → α` and every potential
`φ` with strong (finite-entropy) one-symbol exponential summability and uniform vanishing variation,
the upper topological pressure limit `⨅ n, topPressure (upperShift F n) φ`, the intrinsic
topological pressure `topPressure X φ`, and the variational pressure `variationalPressure X φ` all
coincide and are strictly less than `⊤`; whenever this common value exceeds `⊥`, `X` possesses a
shift-invariant `L¹` equilibrium state attaining `variationalPressure X φ`. -/
theorem upper_variational_principle {α : Type*} [Countable α] [Nonempty α]
    [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {X : Set (ℤ → α)} {F : ℕ → List α} (hF : IsForbiddenPresentation X F)
    {φ : (ℤ → α) → ℝ} (hsum : IsStronglyOneSummable φ)
    (hvan : HasUniformVanishingVariation φ) :
    Tendsto (fun n : ℕ => topPressure (upperShift F n) φ) atTop
        (nhds (variationalPressure X φ)) ∧
      (⨅ n : ℕ, topPressure (upperShift F n) φ) = variationalPressure X φ ∧
      topPressure X φ = variationalPressure X φ ∧
      variationalPressure X φ < ⊤ ∧
      (⊥ < variationalPressure X φ → ∃ μ : Measure (ℤ → α), IsEquilibriumState X φ μ) := by
 classical
 have:BorelSpace α:=⟨fB (fun s _=>MeasurableSpace.measurableSet_generateFrom (k1 s))
  (MeasurableSpace.generateFrom_le fun _ _=>.of_discrete)⟩
 have:SecondCountableTopology α:=DiscreteTopology.secondCountableTopology_of_countable
 have:BorelSpace (ℤ→α):=Pi.borelSpace
 have nc:eA φ:=ct hsum;have hT:Continuous φ:=cu hvan;have hl:=mJ X nc
 have ng:∀ n,X⊆dM F n:=fun n x hx i _=>(hF.2 x).mp hx i
 have nd:Antitone (fun n:ℕ=>dT (dM F n) φ):= fun _ _ c=>aJ (a5 F c) φ
 have an:dT X φ≤⨅ n:ℕ,dT (dM F n) φ:= le_iInf fun n=>aJ (ng n) φ;rcases hsum with⟨s,t,⟨mO,hM⟩,c1,e0⟩
 have hs:Summable (fun a:α=>exp (s a)):=by
  have c:{a:α|¬ exp (t*s a)≤1}.Finite:=
   Filter.eventually_cofinite.mp (((gH.mp e0.tendsto_cofinite_zero).2 1 fr).mono fun _ ha=>ha.le)
  classical
  refine iP (f:=fun b=>exp (t*s b)+if b∈c.toFinset then exp (s b) else 0)
   (fun _=>(eE _).le) (fun a=>?_)
   (e0.add (summable_of_ne_finset_zero (s:=c.toFinset) fun a ha=>eX ha))
  by_cases ha:a∈c.toFinset
  · simp only[ha,↓reduceIte];linarith only[(eE (t*s a)).le]
  · simp only[ha,↓reduceIte,gq]
    have d1:exp (t*s a)≤1:=(by by_contra fu;exact ha (c.mem_toFinset.mpr fu))
    have d:s a≤0:=nonpos_of_mul_nonpos_right (l7.mp d1) mO;exact f8.mpr (by nlinarith only[d,mO,hM])
 let Y:fW:=⨅ n:ℕ,dT (dM F n) φ;have c2:Y<⊤:= gE (iInf_le _ 0) (gE (aX _ c1 hs) (iJ _))
 have e3:⊥<Y→∃ μ:g7 (ℤ→α),ek X μ∧gi φ μ ∧ Y≤(eg μ).toEReal+((∫ x,φ x ∂μ:ℝ):fW):=by
  intro aq
  obtain⟨e,hS⟩:∃ r:ℝ,Y=(r:fW):=⟨Y.toReal,(EReal.coe_toReal c2.ne aq.ne').symm⟩;let n2:ℝ:=e-1
  let Zs:ℝ:=∑' a:α,exp (s a);let Zt:ℝ:=∑' a:α,exp (t*s a);have hZs:0<Zs:=(cy hs).1
  have hZt:0<Zt:=(cy e0).1
  have Q:∀ x,φ x≤log Zs:=fun x=> (c1 x).trans ((cy hs).2 (x 0));let d:ℝ:=max 0 (log Zs)
  have mW:∀ k:ℕ,
    let pn:ℝ:=e-1/((k+1:ℕ):ℝ)
    let Cn:ℝ:=max 0 ((max 0 (log Zt)-t*pn)/(1-t))+ max 0 (d+(max 0 (log Zt)-pn)/(1-t))
    ∃ μ:g7 (ℤ→α),eY μ ∧ μ (dM F (k+1))ᶜ=0 ∧ (∀ j:ℤ,∃ B:fw α,μ {x:ℤ→α|x j∉B}=0)∧
     (∀ E:lP (ℤ→α),gI E → |μ.real (dP⁻¹'E)-μ.real E|≤2/((k+1:ℕ):ℝ))∧
     (∀ A:fw α,μ.real {x:ℤ→α|x 0∉A}*(-log (∑' a:{a:α//a∉A},exp (t*s a.1)))≤
       log 2+max 0 (log Zt)+(1-t)*d-pn + 4*(d+|pn|)/((k+1:ℕ):ℝ))∧
     gi φ μ ∧
     (∀ m:ℕ,gi (dH φ m) μ)∧
     ∫ x,(log Zs-φ x) ∂μ ≤ log Zs+(max 0 (log Zt)-pn + 4*(d+|pn|)/((k+1:ℕ):ℝ))/(1-t)∧
     (∀ m:ℕ,1≤m→m≤k+1 → (m:ℝ)*(pn-(4*(d+|pn|)+4*Cn + 4*(m:ℝ)*(Cn+d))/((k+1:ℕ):ℝ))≤
       (dW μ m).toReal+∫ x,dH φ m x ∂μ):=fun k=>by
   have nf:((e-1/((k+1:ℕ):ℝ):ℝ):fW)< dT (dM F (k+1)) φ:=by
    refine eO ?_ (iInf_le (fun n=>dT (dM F n) φ) (k+1))
    change _<Y;rw[hS,iA]
    have:(0:ℝ)<1/((k+1:ℕ):ℝ):=by positivity
    linarith only[this]
   rcases c0 (a7 F (k+1)) mO hM c1 hs e0 nf (k+1) (iS k) with⟨μ,Z,h2,v,l,c,D,G,q,o⟩
   exact⟨μ,Z,h2,v,l,c,D,G,q,o⟩
  let c:ℕ→g7 (ℤ→α):=fun k=>fH (mW k);have o:=fun k=>fS (mW k);let dq:ℕ→iH (ℤ→α):=fun k=>⟨c k,(o
   k).1⟩;let J:ℝ:=max 1 (log 2+max 0 (log Zt)+(1-t)*d-(e-1)+ 4*(d+|e|+1));have I:0<J:=eO fr (fm _ _)
  have g1:∀ η>(0:ℝ),∃ A:fw α,∀ k:ℕ,(c k).real {x:ℤ→α|x 0∉A}≤η:=by
   intro η v;let l:ℝ:=min (1/2) (exp (-(J/η)));have O:0<l:=lt_min (by norm_num) (eE _)
   have W:=e0.hasSum;rw[HasSum,SummationFilter.unconditional_filter] at W
   obtain⟨A,hA⟩:∃ A:fw α,Zt-l<∑ a∈A,exp (t*s a):=((gH.mp W).1 _ (by linarith only[O])).exists
   have S:(∑' a:{a:α//a∉A},exp (t*s a.1))≤l:=by
    have hH:(∑ a∈A,exp (t*s a))+
      (∑' a:{a:α//a∉A},exp (t*s a.1))=Zt:=
     e0.sum_add_tsum_compl
    linarith only[hA,hH]
   refine⟨A,fun k=>?_⟩
   let G:ℝ:=∑' a:{a:α//a∉A},exp (t*s a.1);by_cases T:G=0
   · have q:∀ a:{a:α//a∉A},exp (t*s a.1)=0:=fun a=>
      fB (T▸(e0.subtype _).le_tsum a fun _ _=>(eE _).le) (eE _).le
     have D:{x:ℤ→α|x 0∉A}=∅:=
      Set.eq_empty_of_forall_notMem fun x hx=>(eE (t*s (x 0))).ne' (q ⟨x 0,hx⟩)
     simp only[D,measureReal_empty];exact v.le
   · have H:0<G:=ir (jH fun _=>(eE _).le) (Ne.symm T);have q:J/η≤-log G:=by
      have Z:log G≤-(J/η):=by
       have:=ie H (S.trans (lA _ _))
       rwa[gp] at this
      linarith only[Z]
     have ny:0 < -log G:=eO (gW I v) q;have nU:=(o k).2.2.2.2.1 A
     have e1:(1:ℝ)≤((k+1:ℕ):ℝ):=by exact_mod_cast iS k
     have M:1/((k+1:ℕ):ℝ)≤1:=l9 e1 (by positivity);have D:|e-1/((k+1:ℕ):ℝ)|≤|e|+1:=by
      refine(abs_sub _ _).trans (gU ?_ _)
      rw[abs_of_pos (by positivity)];exact M
     have hv:4*(d+|e-1/((k+1:ℕ):ℝ)|)/((k+1:ℕ):ℝ)≤ 4*(d+|e|+1):=by
      refine(div_le_self (by positivity) e1).trans ?_
      linarith only[D]
     have V:log 2+max 0 (log Zt)+(1-t)*d - (e-1/((k+1:ℕ):ℝ))+
       4*(d+|e-1/((k+1:ℕ):ℝ)|)/((k+1:ℕ):ℝ)≤J:=
      iF (by linarith only[M,hv]) (fg _ _)
     have Z:(c k).real {x:ℤ→α|x 0∉A}*(J/η)≤J:=(eI q fh).trans (nU.trans V)
     have h2:=(g9 (gW I v)).mpr Z;rwa[div_div_cancel₀ I.ne'] at h2
  have hd:∀ j:ℤ,∀ η>(0:ℝ),∃ A:fw α,∀ k:ℕ,(c k).real {x:ℤ→α|x j∉A}≤η:=by
   intro j η v
   have S:∀(r:ℕ) (k:ℕ) (A:fw α),
     |(c k).real {x:ℤ→α|x (r:ℤ)∉A}- (c k).real {x:ℤ→α|x 0∉A}| ≤ 2*(r:ℝ)/((k+1:ℕ):ℝ)∧
     |(c k).real {x:ℤ→α|x (-(r:ℤ))∉A}- (c k).real {x:ℤ→α|x 0∉A}| ≤ 2*(r:ℝ)/((k+1:ℕ):ℝ):=by
    intro r;induction r with
    | zero=>intro k A;simp
    | succ r ih=>
     intro k A;have W:∀ i:ℤ,gI {x:ℤ→α|x i∉A}:=fun i=> (A.finite_toSet.measurableSet.compl).preimage
      (gl i);have q:=(o k).2.2.2.1 {x:ℤ→α|x (r:ℤ)∉A} (W _);have T:dP⁻¹'{x:ℤ→α|x (r:ℤ)∉A}={x:ℤ→α|x
      (((r+1:ℕ):ℤ))∉A}:=(by ext x;simp[shift]);rw[T] at q;have l:=(o k).2.2.2.1 {x:ℤ→α|x
      (-((r+1:ℕ):ℤ))∉A} (W _)
     have V:dP⁻¹'{x:ℤ→α|x (-((r+1:ℕ):ℤ))∉A}={x:ℤ→α|x (-(r:ℤ))∉A}:=by
      ext x;simp only[gS,fj,shift,show -((r+1:ℕ):ℤ)+1=-(r:ℤ) by omega]
     rw[V] at l
     have Z:|(c k).real {x|x (((r+1:ℕ):ℤ))∉A}- (c k).real {x|x 0∉A}| ≤
       |(c k).real {x|x (((r+1:ℕ):ℤ))∉A}-(c k).real {x|x (r:ℤ)∉A}| +
       |(c k).real {x|x (r:ℤ)∉A}-(c k).real {x|x 0∉A}|:=
      abs_sub_le _ _ _
     have h2:|(c k).real {x|x (-((r+1:ℕ):ℤ))∉A}- (c k).real {x|x 0∉A}| ≤
       |(c k).real {x|x (-(r:ℤ))∉A}- (c k).real {x|x (-((r+1:ℕ):ℤ))∉A}| +
       |(c k).real {x|x (-(r:ℤ))∉A}-(c k).real {x|x 0∉A}|:=by
      rw[abs_sub_comm ((c k).real {x|x (-(r:ℤ))∉A})];exact abs_sub_le _ _ _
     have O:2/((k+1:ℕ):ℝ)+2*(r:ℝ)/((k+1:ℕ):ℝ)=2*((r+1:ℕ):ℝ)/((k+1:ℕ):ℝ):=by rw[←k2];push_cast;ring
     exact⟨by linarith only[Z,q,(ih k A).1,O],by linarith only[h2,l,(ih k A).2,O]⟩
   rcases g1 (η/2) (half_pos v) with⟨cM,e2⟩;obtain⟨q,O⟩:∃ q:ℕ,2*(j.natAbs:ℝ)/(η/2)≤(q:ℝ):= jk _;let
    W:ℕ→fw α:=fun k=>fH ((o k).2.2.1 j);let A:fw α:=cM∪(dI q).biUnion W;refine⟨A,fun k=>?_⟩
   by_cases hk:k<q
   · have d2:{x:ℤ→α|x j∉A}⊆{x:ℤ→α|x j∉W k}:=fun x hx h=> hx (gZ _ (eZ.mpr ⟨k,eN.mpr hk,h⟩))
     have h0:c k {x:ℤ→α|x j∉A}=0:= jw d2 (fS ((o k).2.2.1 j));simp only[gL,h0,j9];exact v.le
   · have l:2*(j.natAbs:ℝ)/((k+1:ℕ):ℝ)≤η/2:=by
      rw[gQ (by positivity)];have Z:=(gQ (half_pos v)).mp O
      have h2:(q:ℝ)≤((k+1:ℕ):ℝ):=by exact_mod_cast (by omega:q≤k+1)
      nlinarith only[Z,h2,v]
     have T:|(c k).real {x|x j∉A}-(c k).real {x|x 0∉A}|≤η/2:=by
      rcases Int.natAbs_eq j with hj|hj
      · rw[hj];exact(S j.natAbs k A).1.trans l
      · rw[hj];exact(S j.natAbs k A).2.trans l
     have V:(c k).real {x|x 0∉A}≤η/2:=by
      have:eY (c k):=(o k).1
      exact(measureReal_mono (μ:=c k) (show {x:ℤ→α|x 0∉A}⊆{x:ℤ→α|x 0∉cM} from
        fun x hx h=>hx (gr _ h)) (iQ _ _)).trans (e2 k)
     linarith only[(l4.mp T).2,V]
  have mT:IsTightMeasureSet {((p:ProbabilityMeasure (ℤ→α)):Measure (ℤ→α))|p∈Set.range dq}:=by
   rw[MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le];intro V W
   let G:ℝ:=if V=⊤ then 1/2 else min (1/2) (V.toReal/2);have H:0<G:=by
    dsimp only[G];split_ifs with h
    · norm_num
    · exact lt_min (by norm_num) (half_pos (im W.ne' h))
   have nl:ofReal G<V:=by
    dsimp only[G];split_ifs with h
    · rw[h];exact lF
    · have nf:min (1/2:ℝ) (V.toReal/2)<V.toReal:=(lA _ _).trans_lt (half_lt_self (im W.ne' h))
      simpa only[hY h] using (iU (im W.ne' h)).mpr nf
   have nx:=fun j:ℤ=>hd j ((G/3)*(1/2:ℝ)^j.natAbs) (by positivity);let Aj:ℤ→fw α:=fun j=>fH (nx j)
   let K:lP (ℤ→α):=er.pi fun j:ℤ=>(Aj j:lP α)
   refine⟨K,isCompact_univ_pi fun j=>(Aj j).finite_toSet.isCompact,?_⟩
   rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
   have:eY (c k):=(o k).1
   have nX:Kᶜ=⋃ j:ℤ,{x:ℤ→α|x j∉Aj j}:=by
    ext x;simp only[K,kD,Set.mem_univ_pi,not_forall,iN,fj,Finset.mem_coe]
   have H:Summable (fun j:ℤ=>(G/3)*(1/2:ℝ)^j.natAbs)∧ (∑' j:ℤ,(G/3)*(1/2:ℝ)^j.natAbs)=G:=by
    have l:Summable (fun n:ℕ=>(1/2:ℝ)^n):= iX (by norm_num) (by norm_num)
    have v:(∑' n:ℕ,(1/2:ℝ)^n)=2:=(by rw[j8 (by norm_num) (by norm_num)];norm_num)
    have nw:Summable (fun n:ℕ=>(1/2:ℝ)^(n+1)):=(fU 1).mpr l;have T:(∑' n:ℕ,(1/2:ℝ)^(n+1))=1:=by
     have:=l.sum_add_tsum_nat_add 1
     simp only[mB,jl,kf,v] at this;linarith only[this]
    have hp:HasSum (fun n:ℕ=>(1/2:ℝ)^(n:ℤ).natAbs) 2:=by
     simpa only[Int.natAbs_natCast,v] using l.hasSum
    have nW:HasSum (fun n:ℕ=>(1/2:ℝ)^(-(↑(n+1):ℤ)).natAbs) 1:=by
     simpa only[Int.natAbs_neg,Int.natAbs_natCast,T] using nw.hasSum
    have S:HasSum (fun j:ℤ=>(1/2:ℝ)^j.natAbs) (2+1):= HasSum.of_nat_of_neg_add_one hp nW
    refine⟨S.summable.mul_left (G/3),?_⟩
    rw[tsum_mul_left,S.tsum_eq];ring
   calc
     (dq k:Measure (ℤ→α)) Kᶜ
     ≤ ∑' j:ℤ,(c k) {x:ℤ→α|x j∉Aj j}:=by rw[nX];exact measure_iUnion_le _
    _ ≤ ∑' j:ℤ,ofReal ((G/3)*(1/2:ℝ)^j.natAbs):=
      fA fun j=>by
       exact(hY (iQ _ _)).symm.trans_le (eM (fS (nx j) k))
    _ = ofReal G:=by
      rw[←gD (fun _=>by positivity) H.1,H.2]
    _ ≤ V:=nl.le
  have m7:IsCompact (closure (Set.range dq)):= isCompact_closure_of_isTightMeasureSet mT
  obtain⟨S,_,mR⟩:∃ S∈closure (Set.range dq),MapClusterPt S gf dq:=
   m7.exists_clusterPt (tendsto_principal.mpr (fc fun k=>subset_closure (Set.mem_range_self k)))
  let μ:g7 (ℤ→α):=(S:g7 (ℤ→α));have G:eY μ:=S.prop;have hf:μ Xᶜ=0:=by
   have T:Xᶜ=⋃ i:ℕ,⋃ j:ℤ,{x:ℤ→α|dX (F i) x j}:=by
    ext x;simp only[kD,hF.2 x,not_forall,not_not,Occurs,iN,fj]
   rw[T];refine measure_iUnion_null fun i=>measure_iUnion_null fun j=>?_
   have l:=cK mR (cG (F i) j)
   have H:∀ᶠ k in gf,(c k).real {x:ℤ→α|dX (F i) x j}≤0:=
    (eV i).mono fun k hk=>by
     have d2:{x:ℤ→α|dX (F i) x j}⊆(dM F (k+1))ᶜ:= fun x v nP=>nP i (i7 hk) ⟨j,v⟩
     have h0:c k {x:ℤ→α|dX (F i) x j}=0:= jw d2 (o k).2.1;simp only[gL,h0,j9,f7]
   have v:μ.real {x:ℤ→α|dX (F i) x j}≤0:= cL l H
   have nH:μ.real {x:ℤ→α|dX (F i) x j}=0:= fB v fh;exact(measureReal_eq_zero_iff (h:=iQ μ _)).mp nH
  have hD:Measure.map dP μ=μ:=by
   have:eY (Measure.map dP μ):=⟨by rw[fY ac jQ,kE,measure_univ]⟩
   refine cS fun r w _=>?_
   let E:lP (ℤ→α):={x:ℤ→α|dX w x (-(r:ℤ))};have l:IsClopen E:=cG w (-(r:ℤ));have nn:IsClopen
    (dP⁻¹'E):=l.preimage ab;let v:iH (ℤ→α)→ℝ:=fun p=> (p:g7 (ℤ→α)).real (dP⁻¹'E)-(p:g7 (ℤ→α)).real E
   have T:MapClusterPt (v S) gf (v∘dq):= cI mR ((cH nn).sub (cH l)).continuousAt;have nu:v S=0:=by
    refine fB ?_ ?_
    · refine gV fun V W=>?_
      rw[eP];obtain⟨q,O⟩:=jk (2/V);refine cL T ((eV q).mono fun k hk=>?_)
      refine(le_abs_self _).trans (((o k).2.2.2.1 E l.isOpen.measurableSet).trans ?_)
      rw[gQ (by positivity)];have Z:=(gQ W).mp O
      have h2:(q:ℝ)≤((k+1:ℕ):ℝ):=by exact_mod_cast (by omega:q≤k+1)
      nlinarith only[Z,h2,W]
    · refine gV fun V W=>?_
      obtain⟨q,O⟩:=jk (2/V)
      have:=cR T (a:=-V)
       ((eV q).mono fun k hk=>by
        have H:=(l4.mp ((o k).2.2.2.1 E l.isOpen.measurableSet)).1;have d1:2/((k+1:ℕ):ℝ)≤V:=by
         rw[gQ (by positivity)];have Z:=(gQ W).mp O
         have h2:(q:ℝ)≤((k+1:ℕ):ℝ):=by exact_mod_cast (by omega:q≤k+1)
         nlinarith only[Z,h2,W]
        change -(2/((k+1:ℕ):ℝ))≤(c k).real (dP⁻¹'E)-(c k).real E at H
        change -V≤(c k).real (dP⁻¹'E)-(c k).real E
        linarith only[H,d1])
      linarith only[this]
   have H:μ.real (dP⁻¹'E)=μ.real E:=sub_eq_zero.mp nu
   have:eY μ:=G
   rw[fY ac l.isOpen.measurableSet,←hY (iQ μ (dP⁻¹'E)),←hY (iQ μ E)];exact fD ofReal H
  have H:gi φ μ:=by
   let T:(ℤ→α)→ℝ:=fun x=>log Zs-φ x;have v:∀ x,0≤T x:=fun x=>sub_nonneg.mpr (Q x);have l:Continuous
    T:=kO.sub hT;let hC:ℝ:=max 0 (log Zs + (max 0 (log Zt)-(e-1)+4*(d+|e|+1))/(1-t))
   have:eY μ:=G
   have hV:∀ R:ℕ,∫ x,min (R:ℝ) (T x) ∂μ≤hC:=fun R=>by
    let g:jW (ℤ→α) ℝ:=
     ik ⟨fun x=>min (R:ℝ) (T x),kO.min l⟩ (2*(R:ℝ)) fun x y=>by
      have m0:0≤min (R:ℝ) (T x):=le_min (eU R) (v x);have m6:0≤min (R:ℝ) (T y):=le_min (eU R) (v y)
      have ni:min (R:ℝ) (T x)≤(R:ℝ):=lk _ _;have n0:min (R:ℝ) (T y)≤(R:ℝ):=lk _ _
      simp only[ContinuousMap.coe_mk,kp,l4];constructor<;>linarith only[m0,m6,ni,n0]
    have nt:=cI mR (gg g).continuousAt;refine cL nt (fc fun k=>?_)
    change ∫ x,min (R:ℝ) (T x) ∂(c k)≤hC
    have:eY (c k):=(o k).1
    have np:∫ x,min (R:ℝ) (T x) ∂(c k)≤∫ x,T x ∂(c k):=
     integral_mono (g.integrable (μ:=c k)) ((g0 _).sub (o k).2.2.2.2.2.1) fun x=>lA _ _
    have e1:(1:ℝ)≤((k+1:ℕ):ℝ):=by exact_mod_cast iS k
    have M:1/((k+1:ℕ):ℝ)≤1:=l9 e1 (by positivity);have D:|e-1/((k+1:ℕ):ℝ)|≤|e|+1:=by
     refine(abs_sub _ _).trans (gU ?_ _)
     rw[abs_of_pos (by positivity)];exact M
    have hv:4*(d+|e-1/((k+1:ℕ):ℝ)|)/((k+1:ℕ):ℝ)≤
      4*(d+|e|+1):=
     (div_le_self (by positivity) e1).trans (by linarith only[D])
    have ho:(max 0 (log Zt)-(e-1/((k+1:ℕ):ℝ))+ 4*(d+|e-1/((k+1:ℕ):ℝ)|)/((k+1:ℕ):ℝ))/(1-t)≤
      (max 0 (log Zt)-(e-1)+4*(d+|e|+1))/(1-t):=
     e9 (by linarith only[M,hv]) (by linarith only[hM])
    exact(np.trans (o k).2.2.2.2.2.2.2.1).trans ((gU ho (log Zs)).trans (fg _ _))
   have nb:∫⁻ x,ofReal (T x) ∂μ≤ofReal hC:=by
    have nA:∀ x,ofReal (T x)=⨆ R:ℕ,ofReal (min (R:ℝ) (T x)):=by
     intro x;refine fB ?_ (fx fun R=>eM (lA _ _))
     obtain⟨R,hR⟩:=jk (T x);exact il R (by rw[kt hR])
    simp_rw[nA]
    rw[lintegral_iSup (fun R=>(kO.min l).measurable.ennreal_ofReal) (fun n3 n1 nF x=>eM
      (min_le_min_right _ (mw.mpr nF)))]
    refine fx fun R=>?_
    have hK:gi (fun x=>min (R:ℝ) (T x)) μ:=
     (ik ⟨fun x=>min (R:ℝ) (T x),kO.min l⟩ (2*(R:ℝ)) fun x y=>by
       have m0:=le_min (eU R) (v x);have m6:=le_min (eU R) (v y)
       simp only[ContinuousMap.coe_mk,kp,l4]
       constructor<;>linarith only[m0,m6,lk (R:ℝ) (T x),lk (R:ℝ) (T y)]).integrable (μ:=μ)
    rw[←ofReal_integral_eq_lintegral_ofReal hK (fc fun x=>le_min (eU R) (v x))];exact eM (hV R)
   have:eY μ:=G
   have hq:gi T μ:=⟨l.aestronglyMeasurable,by
    rw[hasFiniteIntegral_iff_ofReal (fc v)]
    exact gE nb lF⟩
   have m8:φ=fun x=>log Zs-T x:=funext fun x=>by dsimp only[T];ring
   rw[m8];exact(g0 _).sub hq
  have P:ek X μ:=⟨G,hf,hD⟩;have hL:∀ m:ℕ,1≤m → (m:ℝ)*e≤(dW μ m).toReal+(m:ℝ)*∫ x,φ x ∂μ:=by
   intro m hm
   have:eY μ:=G
   have v:gi (dH φ m) μ:=a0 P.2.2 H m
   have mQ:∫ x,dH φ m x ∂μ=(m:ℝ)*∫ x,φ x ∂μ:= aZ P.2.2 H m;rw[←mQ];refine gV fun V W=>?_
   let he:ℝ:=(V/4)*exp 1/((m:ℝ)*Zs^(m-1)+1);have cw:0<he:=by positivity
   have hE:=hs.hasSum;rw[HasSum,SummationFilter.unconditional_filter] at hE
   obtain⟨cM,e2⟩:∃ cM:fw α,Zs-he<∑ a∈cM,exp (s a):=((gH.mp hE).1 _ (by linarith only[cw])).exists
   obtain⟨ns,hQ⟩:=exists_surjective_nat α;let AN:ℕ→fw α:=fun N=>cM∪(dI N).image ns
   let k0:ℕ→lP (ℤ→α):=fun N=>⋃ w∈c3 (AN N) m,dG w
   have g2:Tendsto (fun N:ℕ=> ∫ x,Set.indicator (k0 N)ᶜ (fun y=>|dH φ m y|) x ∂μ) gf (nhds 0):=by
    have nT:=cJ (μ:=μ) (F:=fun N x=>Set.indicator (k0 N)ᶜ (fun y=>|dH φ m y|) x) (f:=fun _=>(0:ℝ))
     (fun x=>|dH φ m x|)
     (fun N=>v.norm.aestronglyMeasurable.indicator ((c3 (AN N) m).measurableSet_biUnion fun w _=>
       ar w).compl)
     v.norm
     (fun N=>fc fun x=>by
      rw[lK,kU];split_ifs
      · rw[abs_abs]
      · rw[abs_zero];exact lM _)
     (fc fun x=>by
      let l:ℕ→ℕ:=fun j=>fH (hQ (x (j:ℤ)));let T:ℕ:=(dI m).sup fun j=>l j+1
      refine tendsto_atTop_of_eventually_const (i₀:=T) fun N hN=> go (Set.notMem_compl_iff.mpr ?_) _
      refine kw ((c4 (AN N) m (au x 0 m)).mpr ⟨av x 0 m,fun a ha=>?_⟩) (aw x 0 m)
      rcases gd ha with⟨j,hj,rfl⟩;have hg:j<m:=by rwa[av] at hj
      rw[a3,eP];refine gZ _ (ff.mpr ⟨l j,eN.mpr ?_,fS (hQ (x (j:ℤ)))⟩)
      exact eO (fE _) ((fG (f:=fun j=>l j+1) (eN.mpr hg)).trans hN))
    simpa only[integral_zero] using nT
   obtain⟨fs,m5⟩:∃ fs:ℕ,
     ∫ x,Set.indicator (k0 fs)ᶜ (fun y=>|dH φ m y|) x ∂μ<V/2:=
    ((gH.mp g2).2 (V/2) (half_pos W)).exists
   let A:fw α:=AN fs
   have hA:Zs-he<∑ a∈A,exp (s a):=eO e2 (eQ subset_union_left fun _ _ _=>(eE _).le)
   have nv:(m:ℝ)*Zs^(m-1)*(∑' a:{a:α//a∉A},exp (s a.1))/ exp 1≤V/4:=by
    have Z:(∑' a:{a:α//a∉A},exp (s a.1))≤he:=by
     have hH:(∑ a∈A,exp (s a))+ (∑' a:{a:α//a∉A},exp (s a.1))=Zs:=hs.sum_add_tsum_compl
     linarith only[hA,hH]
    have h2:(m:ℝ)*Zs^(m-1)*(∑' a:{a:α//a∉A},exp (s a.1))≤
      (m:ℝ)*Zs^(m-1)*he:=
     eI Z (by positivity)
    rw[gQ (eE 1)];refine h2.trans ?_;dsimp only[he];rw[mul_div_assoc',gQ (by positivity)]
    have:(0:ℝ)≤(V/4)*exp 1:=by positivity
    nlinarith only[this]
   let Em:lP (ℤ→α):=k0 fs
   have hh:∀ R:ℕ,
     (m:ℝ)*e-(V/2)≤
      (∑ w∈c3 A m,dJ (μ.real (dG w)))+ ∑ w∈c3 A m,∫ x in dG w,max ((m:ℝ)*d-(R:ℝ)) (dH φ m x) ∂μ:=by
    intro R;have gn:Continuous (dH φ m):= continuous_finsetSum _ fun j _=>hT.comp (ab.iterate j)
    have fv:∀ x,dH φ m x≤(m:ℝ)*d:=fun x=>by
     calc
      dH φ m x≤∑ _∈dI m,d:= e4 fun _ _=>(Q _).trans (fg _ _)
      _ =(m:ℝ)*d:=by rw[f5,f9,fo]
    let gw:e7 α→jW (ℤ→α) ℝ:=fun w=>
     let l:=cG w 0;let fn:(ℤ→α)→ℝ:=Set.indicator (dG w) (fun x=>max ((m:ℝ)*d-(R:ℝ)) (dH φ m x))
     have nI:Continuous fn:=by
      rw[i2];intro x
      have nZ:Continuous (fun y=>max ((m:ℝ)*d-(R:ℝ)) (dH φ m y)):= kO.max gn;by_cases hx:x∈dG w
      · exact(nZ.continuousOn.congr fun y T=>iD T _).continuousAt (l.isOpen.mem_nhds hx)
      · exact(iG.congr fun y T=>go T _).continuousAt (l.isClosed.isOpen_compl.mem_nhds hx)
     ik ⟨fn,nI⟩ (2*((m:ℝ)*d+(R:ℝ))) fun x y=>by
      have nz:∀ z,|fn z|≤(m:ℝ)*d+(R:ℝ):=fun z=>by
       dsimp only[fn];rw[kU];split_ifs
       · rw[l4];constructor
         · linarith only[fm ((m:ℝ)*d-(R:ℝ)) (dH φ m z),
            show(0:ℝ)≤(m:ℝ)*d by have:0≤d:=fm _ _;positivity]
         · linarith only[max_le (sub_le_self ((m:ℝ)*d) (eU R)) (fv z),eU (α:=ℝ) R]
       · rw[abs_zero];have:0≤d:=fm _ _;positivity
      simp only[ContinuousMap.coe_mk,kp];refine(abs_sub _ _).trans ?_
      linarith only[nz x,nz y]
    let Φ:iH (ℤ→α)→ℝ:=fun p=>
     (∑ w∈c3 A m,dJ ((p:g7 (ℤ→α)).real (dG w)))+ ∑ w∈c3 A m,∫ x,gw w x ∂(p:g7 (ℤ→α))
    have hc:Continuous Φ:=by
     refine Continuous.add (continuous_finsetSum _ fun w _=> Real.continuous_negMulLog.comp ?_)
      (continuous_finsetSum _ fun w _=> gg (gw w))
     let l:=cG w 0;have nD:Continuous (Set.indicator (dG w) (fun _:ℤ→α=>(1:ℝ))):=by
      rw[i2];intro x;by_cases hx:x∈dG w
      · exact(iG.congr fun y T=>iD T _).continuousAt (l.isOpen.mem_nhds hx)
      · exact(iG.congr fun y T=>go T _).continuousAt (l.isClosed.isOpen_compl.mem_nhds hx)
     let T:jW (ℤ→α) ℝ:=
      ik ⟨_,nD⟩ 2 fun x y=>by
       simp only[ContinuousMap.coe_mk,kp,kU];split_ifs<;>norm_num
     have hi:∀ p:iH (ℤ→α),
       ∫ x,T x ∂(p:g7 (ℤ→α))=(p:g7 (ℤ→α)).real (dG w):=
      fun p=>by
       change ∫ x,Set.indicator (dG w) (fun _=>(1:ℝ)) x ∂_ = _
       rw[integral_indicator (ar w),setIntegral_one_eq_measureReal]
     simpa only[hi] using gg T
    have hz:∀ k:ℕ,
      (dW (c k) m).toReal+∫ x,dH φ m x ∂(c k)≤ Φ (dq k)+V/4:=fun k=>by
     have:eY (c k):=(o k).1
     have bq:gi (dH φ m) (c k):=(o k).2.2.2.2.2.2.1 m;let Bj:ℕ→fw α:=fun j=>fH ((o k).2.2.1 (j:ℤ))
     let T:fw α:=A∪(dI m).biUnion Bj
     let l:fw {w:e7 α//w.length=m}:= cO (c3 T m) m fun u hu=>((c4 T m u).mp hu).1
     have ew:∀ w:{w:e7 α//w.length=m},w∉l →
       (c k) (dG w.1)=0:=fun w na=>by
      have fu:w.1∉c3 T m:=fun hw=>na (cP.mpr hw);rw[c4] at fu;have nL:∃ a∈w.1,a∉T:=by
       by_contra hn;exact fu ⟨w.2,fun a ha=>by
        by_contra m2;exact hn ⟨a,ha,m2⟩⟩
      rcases nL with⟨a,ha,m2⟩;rcases gd ha with⟨j,hj,rfl⟩;have hg:j<m:=by rwa[w.2] at hj
      exact jw (fun x hx=>show x (j:ℤ)∉Bj j from fun no=>by
       have:=hx ⟨j,hj⟩;simp only[eP,eC] at this
       exact m2 (gZ _ (eZ.mpr ⟨j,eN.mpr hg,this▸no⟩)))
       (fS ((o k).2.2.1 (j:ℤ)))
     have nm:(dW (c k) m).toReal =∑ w∈l,dJ ((c k).real (dG w.1)):=by
      have nS:dW (c k) m =
        ∑ w∈l,ofReal (dJ ((c k).real (dG w.1))):=
       lm fun w na=>by
        simp only[gL,ew w na,j9,gA,ka]
      rw[nS,←fF fun _ _=> f3 fh gy,fk (fK fun _ _=> f3 fh gy)]
     have mU:∫ x,dH φ m x ∂(c k)=∑ w∈l,∫ x in dG w.1,dH φ m x ∂(c k):=by
      let U:=⋃ w∈l,dG w.1
      have nN:gI U:=l.measurableSet_biUnion fun w _=> ar w.1;have nY:(c k) Uᶜ=0:=by
       have d2:Uᶜ⊆⋃ j∈dI m,{x:ℤ→α|x (j:ℤ)∉Bj j}:=fun x hx=>by
        by_contra hnb;apply hx
        have hn:∀ a∈au x 0 m,a∈T:=fun a ha=>by
         rcases gd ha with⟨j,hj,rfl⟩;have hg:j<m:=by rwa[av] at hj
         rw[a3,eP];refine gZ _ (eZ.mpr ⟨j,eN.mpr hg,?_⟩)
         by_contra hnj;exact hnb (kw (eN.mpr hg) hnj)
        have nV:au x 0 m∈c3 T m:=(c4 T m _).mpr ⟨av x 0 m,hn⟩
        exact kw ((cP (w:=⟨_,av x 0 m⟩)).mpr nV) (aw x 0 m)
       exact jw d2 (nonpos_iff_eq_zero.mp ((measure_biUnion_finset_le (μ:=c k) (dI m)
         fun j=>{x:ℤ→α|x (j:ℤ)∉Bj j}).trans_eq
        (ki fun j _=>fS ((o k).2.2.1 (j:ℤ)))))
      rw[←integral_add_compl nN bq,setIntegral_measure_zero _ nY,gq,
       integral_biUnion_finset l (fun w _=>ar w.1)
        (fun hr _ hP _ m3=>ij.mpr fun x Z h2=>m3 (f6 (jF (hr.2.trans hP.2.symm) fun i m1 nj=>by
          rw[←Z ⟨i,m1⟩,←h2 ⟨i,nj⟩])))
        (fun w _=>bq.integrableOn)]
     rw[nm,mU,←fM,←sum_filter_add_sum_filter_not l (fun w=>w.1∈c3 A m)]
     have mP:∑ w∈l with w.1∈c3 A m,
       (dJ ((c k).real (dG w.1))+ ∫ x in dG w.1,dH φ m x ∂(c k))≤Φ (dq k):=by
      have Z:∀ w∈l.filter (fun w=>w.1∈c3 A m),
        ∫ x in dG w.1,dH φ m x ∂(c k)≤ ∫ x,gw w.1 x ∂(c k):=fun w _=>by
       change ∫ x in dG w.1,dH φ m x ∂(c k)≤
        ∫ x,Set.indicator (dG w.1) (fun y=>max ((m:ℝ)*d-(R:ℝ)) (dH φ m y)) x ∂(c k)
       rw[integral_indicator (ar w.1)]
       exact setIntegral_mono bq.integrableOn ((g0 _).sup bq).integrableOn fun _=>fg _ _
      refine(e4 fun w hw=>gU (Z w hw) _).trans ?_
      have nr:(l.filter fun w=>w.1∈c3 A m).image Subtype.val =c3 A m:=by
       ext u;simp only[ff,eJ];constructor
       · rintro⟨w,⟨_,nR⟩,rfl⟩;exact nR
       · intro mS
         have nJ:u∈c3 T m:=(c4 T m u).mpr
          ⟨((c4 A m u).mp mS).1,fun a ha=>gr _ (((c4 A m u).mp mS).2 a ha)⟩
         exact⟨⟨u,((c4 A m u).mp mS).1⟩,⟨cP.mpr nJ,mS⟩,rfl⟩
      change _≤(∑ w∈c3 A m,dJ ((c k).real (dG w)))+ (∑ w∈c3 A m,∫ x,gw w x ∂(c k));refine jD ?_
      have nC:=ja (s:=l.filter fun w=>w.1∈c3 A m)
       (g:=Subtype.val) (f:=fun u:e7 α=> dJ ((c k).real (dG u))+∫ x,gw u x ∂(c k))
       fun _ _ _ _ h=>f6 h
      rw[nr,fM] at nC;exact nC.symm
     have hI:∑ w∈l with w.1∉c3 A m,(dJ ((c k).real (dG w.1))+ ∫ x in dG w.1,dH φ m x ∂(c k))≤V/4:=by
      have nM:∀ w:{w:e7 α//w.length=m},
        ∫ x in dG w.1,dH φ m x ∂(c k)≤ (c k).real (dG w.1)*(w.1.map s).sum:=fun w=>by
       calc
         ∫ x in dG w.1,dH φ m x ∂(c k)
         ≤ ∫ _ in dG w.1,(w.1.map s).sum ∂(c k):=
          setIntegral_mono_on bq.integrableOn (g0 _).integrableOn
           (ar w.1) fun x hx=>by
            have mV:(w.1.map s).sum=∑ j∈dI m,s (x (j:ℤ)):=by
             have:w.1=au x 0 m:=
              (jF (w.2.trans (av x 0 m).symm) fun j nG hj2=>by
                have:=hx ⟨j,nG⟩
                simp only[eC,a3,eP] at this ⊢
                exact this.symm)
             have nQ:au x 0 m=(List.range m).map (fun j:ℕ=>x (j:ℤ)):=
              fa (by simp[au]) fun j _ _=>by
               simp only[au,gs,kM,ml,eP]
             rw[this,nQ,ls];exact cN m fun j=>s (x (j:ℤ))
            rw[mV];exact e4 fun j _=>by
             simpa only[aa,eP] using c1 (dP^[j] x)
        _ =(c k).real (dG w.1)*(w.1.map s).sum:=by
          rw[setIntegral_const,jb]
      refine(e4 fun w _=>gU (nM w) _).trans ?_
      have nq:=cA (l.filter fun w=>w.1∉c3 A m) (p:=fun w=>(c k).real (dG w.1))
       (c:=fun w=>exp ((w.1.map s).sum))
       (fun _ _=>fh) (fun _ _=>eE _)
      simp_rw[gp] at nq;exact nq.trans ((e9 (c5 hs A hm l) (eE 1).le).trans nv)
     linarith only[mP,hI]
    let l:ℝ:=max 0 ((max 0 (log Zt)+t*(|e|+1))/(1-t))+ max 0 (d+(max 0 (log Zt)-(e-1))/(1-t))
    let mY:ℝ:=(m:ℝ)*(1+4*(d+|e|+1)+4*l + 4*(m:ℝ)*(l+d));obtain⟨q,O⟩:=jk (max (m:ℝ) (mY/(V/4)))
    have nK:∀ᶠ k in gf,(m:ℝ)*e-(V/2)≤Φ (dq k):=
     (eV q).mono fun k hk=>by
      have nO:m≤k+1:=by
       have T:m≤q:=by exact_mod_cast ((fm _ _).trans O)
       omega
      have e1:(1:ℝ)≤((k+1:ℕ):ℝ):=by exact_mod_cast iS k
      have M:1/((k+1:ℕ):ℝ)≤1:=l9 e1 (eU _);let pn:=e-1/((k+1:ℕ):ℝ);have D:|pn|≤|e|+1:=by
       refine(abs_sub _ _).trans (gU ?_ _)
       rw[abs_of_pos (by positivity)];exact M
      let Cn:=max 0 ((max 0 (log Zt)-t*pn)/(1-t))+ max 0 (d+(max 0 (log Zt)-pn)/(1-t))
      have hZ:Cn≤l:=kK
       (max_le_max_left 0 (e9 (by have:=neg_abs_le pn;nlinarith only[mO,D,this])
        (by linarith only[hM])))
       (max_le_max_left 0 (gU (e9 (by dsimp only[pn];linarith only[M])
        (by linarith only[hM])) d))
      have mX:=(o k).2.2.2.2.2.2.2.2 m hm nO
      have T:(m:ℝ)*(1/((k+1:ℕ):ℝ)+ (4*(d+|pn|)+4*Cn+4*(m:ℝ)*(Cn+d))/((k+1:ℕ):ℝ))≤ V/4:=by
       rw[←k2,←i3]
       have ho:(m:ℝ)*(1+(4*(d+|pn|)+4*Cn+4*(m:ℝ)*(Cn+d)))≤
         mY:=eI (by
        have m4:(0:ℝ)≤(m:ℝ):=eU m
        nlinarith only[D,hZ,m4]) (eU m)
       refine(e9 ho (by positivity)).trans ?_
       rw[gQ (by positivity)];have Z:=(gQ (by linarith only[W]:0<V/4)).mp ((fg _ _).trans O)
       have h2:(q:ℝ)≤((k+1:ℕ):ℝ):=by exact_mod_cast (by omega:q≤k+1)
       nlinarith only[Z,h2,W]
      have nE:=hz k
      have nB:(m:ℝ)*(pn-(4*(d+|pn|)+4*Cn + 4*(m:ℝ)*(Cn+d))/((k+1:ℕ):ℝ))=
        (m:ℝ)*e-(m:ℝ)*(1/((k+1:ℕ):ℝ)+ (4*(d+|pn|)+4*Cn+4*(m:ℝ)*(Cn+d))/
          ((k+1:ℕ):ℝ)):=by dsimp only[pn];ring
      rw[nB] at mX;linarith only[mX,T,nE]
    have T:=cR (cI mR hc.continuousAt) nK;refine T.trans (jD ?_)
    dsimp only[Φ];congr 1;refine eS rfl fun w _=>?_
    change ∫ x,Set.indicator (dG w) (fun y=>max ((m:ℝ)*d-(R:ℝ)) (dH φ m y)) x ∂μ=_
    exact integral_indicator (ar w)
   have it:Tendsto (fun R:ℕ=>∑ w∈c3 A m,∫ x in dG w,max ((m:ℝ)*d-(R:ℝ)) (dH φ m x) ∂μ) gf
     (nhds (∑ w∈c3 A m,∫ x in dG w,dH φ m x ∂μ)):=by
    refine tendsto_finsetSum _ fun w _=>?_
    have fv:∀ x,dH φ m x≤(m:ℝ)*d:=fun x=>by
     calc
      dH φ m x≤∑ _∈dI m,d:= e4 fun _ _=>(Q _).trans (fg _ _)
      _ =(m:ℝ)*d:=by rw[f5,f9,fo]
    let bound:(ℤ→α)→ℝ:=fun x=>|dH φ m x|+(m:ℝ)*d
    refine cJ bound (fun R=>((g0 _).aestronglyMeasurable.sup v.aestronglyMeasurable).restrict)
     (v.norm.add (g0 _)).integrableOn
     (fun R=>fc fun x=>by
      rw[lK,l4];dsimp only[bound];have l:0≤(m:ℝ)*d:=by have:0≤d:=fm _ _;positivity
      constructor
      · linarith only[fg ((m:ℝ)*d-(R:ℝ)) (dH φ m x),neg_abs_le (dH φ m x),l]
      · rcases max_choice ((m:ℝ)*d-(R:ℝ)) (dH φ m x) with h|h <;>
         rw[h]
        · linarith only[lM (dH φ m x),eU (α:=ℝ) R]
        · linarith only[le_abs_self (dH φ m x),l])
     (fc fun x=>by
      obtain⟨l,D⟩:=jk ((m:ℝ)*d-dH φ m x)
      exact tendsto_atTop_of_eventually_const (i₀:=l) fun R hR=>
       max_eq_right (by
        have:(l:ℝ)≤(R:ℝ):=mw.mpr hR
        linarith only[D,this]))
   have nh:=ge_of_tendsto' (ft.add it) hh;have l:dW μ m≠⊤:=(a2 P H (fR fz (aW X c1 hs m))).1
   have hU:∑ w∈c3 A m,dJ (μ.real (dG w))≤ (dW μ m).toReal:=by
    let sub:fw {w:e7 α//w.length=m}:= cO (c3 A m) m fun u hu=>((c4 A m u).mp hu).1
    have d1:∑ u∈sub,ofReal (dJ (μ.real (dG u.1)))≤ dW μ m:=kS sub
    have T:∀ u:{w:e7 α//w.length=m},
      0≤dJ (μ.real (dG u.1)):=fun _=>
     f3 fh gy
    rw[←fF fun u _=>T u] at d1;have D:=ga l d1;rw[fk (fK fun u _=>T u)] at D
    rwa[cQ (c3 A m) m _ (fun u=>dJ (μ.real (dG u)))] at D
   have M:(∑ w∈c3 A m,∫ x in dG w,dH φ m x ∂μ)≤ (∫ x,dH φ m x ∂μ)+V/2:=by
    have nk:iC (↑(c3 A m)) (dG (α:=α)):=
     fun hr Z hP h2 m3=>ij.mpr fun x ni D=>m3
      (jF (((c4 A m hr).mp Z).1.trans ((c4 A m hP).mp h2).1.symm) fun i m1 nj=>by
       rw[←ni ⟨i,m1⟩,←D ⟨i,nj⟩])
    have mZ:gI Em:=(c3 A m).measurableSet_biUnion fun w _=>ar w
    rw[←integral_biUnion_finset (c3 A m) (fun w _=>ar w) nk fun w _=>v.integrableOn]
    have hH:=integral_add_compl mZ v;have D:-(∫ x in Emᶜ,dH φ m x ∂μ)≤V/2:=by
     rw[←integral_neg]
     have d1:∫ x in Emᶜ, -dH φ m x ∂μ≤∫ x in Emᶜ,|dH φ m x| ∂μ:=
      setIntegral_mono v.neg.integrableOn v.norm.integrableOn fun x=>neg_le_abs _
     refine d1.trans ?_
     rw[←integral_indicator mZ.compl];exact m5.le
    linarith only[hH,D]
   linarith only[nh,hU,M]
  refine⟨μ,P,H,?_⟩
  have q:eg μ<⊤:=(hl.1 μ P H).1;rw[hS,(j4 q.ne).symm,←my,fI];have D:e-∫ x,φ x ∂μ≤(eg μ).toReal:=by
   have v:ofReal (e-∫ x,φ x ∂μ)≤eg μ:=by
    refine le_iInf fun⟨m,hm⟩=>?_
    have O:(0:ℝ)<(m:ℝ):=gB.mpr hm;have M:e-∫ x,φ x ∂μ≤(dW μ m).toReal/(m:ℝ):=by
     rw[g9 O];linarith only[hL m hm,show(e-∫ x,φ x ∂μ)*(m:ℝ)=(m:ℝ)*e-(m:ℝ)*∫ x,φ x ∂μ by ring]
    have l:dW μ m≠⊤:=(a2 P H (fR fz (aW X c1 hs m))).1
    have V:dW μ m/(m:ic)≠⊤:= la l (iZ.mpr hm.ne');rw[←hY V,lb,iK];exact eM M
   have:=ga q.ne v
   by_cases T:0≤e-∫ x,φ x ∂μ
   · rwa[fk T] at this
   · linarith only[not_le.mp T,lD (a:=eg μ)]
  linarith only[D]
 have C:Y=ej X φ:=by
  refine fB ?_ (hl.2.1.trans an)
  by_cases aq:⊥<Y
  · rcases e3 aq with⟨μ,P,fL,c⟩
    exact c.trans (le_iSup₂ (f:=fun(μ:g7 (ℤ→α)) (_:ek X μ∧gi φ μ)=>
     (eg μ).toEReal+((∫ x,φ x ∂μ:ℝ):fW)) μ ⟨P,fL⟩)
  · rw[not_lt,le_bot_iff] at aq;rw[aq];exact ke
 have hB:dT X φ=ej X φ:= fB (an.trans C.le) hl.2.1
 have m9:Tendsto (fun n:ℕ=>dT (dM F n) φ) gf (nhds (ej X φ)):=(by rw[←C];exact jS nd)
 dsimp only[ej] at C;refine⟨m9,C,hB,C▸c2,fun aq=>?_⟩
 rcases e3 (C.symm▸aq) with⟨μ,P,fL,c⟩;refine⟨μ,P,fL,fB ?_ (C▸c)⟩
 exact le_iSup₂ (f:=fun(μ:g7 (ℤ→α)) (_:ek X μ∧gi φ μ)=> (eg μ).toEReal+((∫ x,φ x ∂μ:ℝ):fW)) μ ⟨P,fL⟩
private abbrev mN:=@upper_variational_principle
private lemma c6 {b : Type*} {X : lP (ℤ → b)} {T : ℕ → e7 b × b} {N : b → ℕ} (s : ea X T N)
 (A : fw b) : ∃ n₀ : ℕ, {x ∈ X | ∀ j : ℤ, x j ∈ A} ⊆ dQ T n₀ := by
 classical
 classical
 let M:ℕ:=A.sup N;let n:fw (e7 b × b):=((dI (M+1)).biUnion fun k=>c3 A k)×ˢA
 let l:e7 b × b→ℕ:=fun p=> if h:∃ i:ℕ,T i=p then fH h+1 else 0;refine⟨n.sup l,fun x ⟨o,g⟩ j=>?_⟩
 rcases(s.2 x).mp o j with⟨i,q,c,e⟩;have m:T i∈n:=by
  refine lW.mpr ⟨eZ.mpr ⟨(T i).1.length,eN.mpr ?_,(c4 A _ _).mpr ⟨rfl,fun a u=>?_⟩⟩,e▸g j⟩
  · exact i7 ((s.1 i).2.trans (fG (e▸g j)))
  · rcases gd u with⟨k,t,rfl⟩
    have:=c ⟨k,t⟩;simp only[eC] at this;exact this▸g _
 have d:∃ r:ℕ,T r=T i:=⟨i,rfl⟩;refine⟨fH d,eO (fE _) (by simpa only[l,me d] using fG (f:=l) m),?_⟩
 rw[fS d];exact⟨q,c,e⟩
private lemma c7 {p : Type*} {g : (ℤ → p) → ℝ} {C a : ℝ} (s : 0 ≤ C) (m : 0 < a) (b : a < 1)
 (l : ∀ x y : ℤ → p, x 0 = y 0 → ∀ k : ℕ,
 (∀ j : ℤ, |j| ≤ (k : ℤ) → x j = y j) → |g x - g y| ≤ C * a ^ k)
 (x z : ℤ → p) (L c : ℕ) (d : ∀ u < L, x (u : ℤ) = z (((c + u : ℕ) : ℤ))) :
 dH g L x - ∑ t ∈ dI L, g (dP^[c + t] z) ≤ 2 * C / (1 - a) := by
 have:=s
 dsimp only[dH,birkhoffSum];rw[←iu]
 have f:∀ t∈dI L,g (dP^[t] x)-g (dP^[c+t] z)≤
   C*a^t+C*a^(L-1-t):=fun t e=>by
  have v:t<L:=eN.mp e;let e:=min t (L-1-t)
  have n:∀ j:ℤ,|j|≤(e:ℤ)→
    (dP^[t] x) j=(dP^[c+t] z) j:=fun j q=>by
   have o:=l4.mp q;simp only[aa];let u:ℕ:=(j+(t:ℤ)).toNat
   rw[show j+(t:ℤ)=(u:ℤ) by omega,d u (by omega),show j+((c+t:ℕ):ℤ)=((c+u:ℕ):ℤ) by omega]
  have o:=(le_abs_self _).trans (l _ _ (n 0 (by simp)) e n);dsimp only[e] at o
  rcases min_cases t (L-1-t) with⟨q,_⟩|⟨q,_⟩<;>rw[q] at o
  · linarith only[o,show 0≤C*a^(L-1-t) by positivity]
  · linarith only[o,show 0≤C*a^t by positivity]
 refine(e4 f).trans ?_
 rw[fM,sum_range_reflect (fun t=>C*a^t) L,←two_mul,←gP,
  geom_sum_eq b.ne,show(a^L-1)/(a-1)=(1-a^L)/(1-a) by
   rw[div_eq_div_iff (sub_ne_zero.mpr b.ne) (sub_ne_zero.mpr b.ne.symm)];ring]
 have h:(1-a^L)/(1-a)≤1/(1-a):= e9 (by linarith only[iq m.le L]) (by linarith only[b])
 have:=eI h (by positivity:0≤2*C)
 rw[mul_one_div] at this;linarith only[this]
private lemma c8 {f : Type*} {b : (ℤ → f) → ℝ} {a : ℝ}
 (z : ℤ → f) {P L off rlen : ℕ} (k : P = off + L + rlen) (h : ∀ r < off, a ≤ b (dP^[r] z))
 (j : ∀ r < rlen, a ≤ b (dP^[off + L + r] z)) :
 ((P - L : ℕ) : ℝ) * a ≤ dH b P z - ∑ t ∈ dI L, b (dP^[off + t] z) := by
 have d:dH b P z =
   (∑ r∈dI off,b (dP^[r] z))+(∑ t∈dI L,b (dP^[off+t] z))+ (∑ r∈dI rlen,b (dP^[off+L+r] z)):=by
  dsimp only[dH,birkhoffSum];rw[k,hJ,hJ]
 have l:(off:ℝ)*a≤∑ r∈dI off,b (dP^[r] z):=by
  calc
   (off:ℝ)*a=∑ _∈dI off,a:=by rw[f5,f9,fo]
   _ ≤ _:=e4 fun r c=>h r (eN.mp c)
 have g:(rlen:ℝ)*a≤∑ r∈dI rlen,b (dP^[off+L+r] z):=by
  calc
   (rlen:ℝ)*a=∑ _∈dI rlen,a:=by rw[f5,f9,fo]
   _ ≤ _:=e4 fun r c=>j r (eN.mp c)
 have e:((P-L:ℕ):ℝ)=(off:ℝ)+(rlen:ℝ):=(by rw[show P-L=off+rlen by omega];push_cast;ring)
 rw[e,mE];linarith only[d,l,g]
private lemma c9 {G : Type*} {k c : ℕ → ic} {I : fw G} (P : I.Nonempty) (o : G → ℕ) {d : ℝ} {M : ℕ}
 (z : ∀ L ≥ M, k L ≤ ofReal (exp d) * ∑ i ∈ I, c (L + o i)) : ed k ≤ ed c := by
 refine jd fun r Q=>?_
 match r with
 | ⊥=>exact ke
 | ⊤=>exact absurd Q not_top_lt
 | (b:ℝ)=>
  have A:∃ᶠ L:ℕ in gf,(b:fW)<ec (k L) L∧max M 1≤L:=
   (jV (hu:=by isBoundedDefault) Q).and_eventually (eV (max M 1))
  have j:(0:ℝ)<(I.card:ℝ):=gB.mpr P.card_pos
  have p:∃ᶠ L:ℕ in gf,∃ i∈I,
    ofReal (exp ((L:ℝ)*b)/((I.card:ℝ)*exp d))≤ c (L+o i):=A.mono fun L ⟨q,t⟩=>by
   have E:0<L:=by omega
   have x:k L≠0:=fun h=>by simp[erealLogDiv,h] at q
   have D:ofReal (exp ((L:ℝ)*b))≤k L:=by
    by_cases f:k L=⊤
    · rw[f];exact le_top
    · simp only[erealLogDiv,x,f,↓reduceIte,iA,lt_div_iff₀ (gB.mpr E:(0:ℝ)<(L:ℝ))] at q;rw[←hY f]
      exact eM ((km (im x f)).mp (by rwa[kg] at q)).le
   have C:=D.trans (z L (le_of_max_le_left t));by_contra q
   have v:(∑ i∈I,c (L+o i))<
     ∑ _∈I,ofReal (exp ((L:ℝ)*b)/((I.card:ℝ)*exp d)):=
    ENNReal.sum_lt_sum_of_nonempty P fun i t=>lB fun h=>q ⟨i,t,h⟩
   rw[f5,fo,←ENNReal.ofReal_natCast] at v
   have w:=(ENNReal.mul_lt_mul_iff_right (io.mpr (eE d)).ne' fz).mpr v
   rw[←fl (eU _),←fl (eE d).le,show exp d*((I.card:ℝ)* (exp ((L:ℝ)*b)/((I.card:ℝ)*exp d)))=
     exp ((L:ℝ)*b) by field_simp[j.ne']] at w
   exact not_le.mpr w C
  obtain⟨i,_,l⟩:∃ i∈I,∃ᶠ L:ℕ in gf,ofReal (exp ((L:ℝ)*b)/((I.card:ℝ)*exp d))≤ c (L+o i):=by
   by_contra q
   have w:∀ S:fw G,(∀ i∈S,∀ᶠ L:ℕ in gf,¬ ofReal (exp ((L:ℝ)*b)/((I.card:ℝ)*exp d))≤
      c (L+o i))→∀ᶠ L:ℕ in gf,∀ i∈S,
     ¬ ofReal (exp ((L:ℝ)*b)/((I.card:ℝ)*exp d))≤ c (L+o i):=fun S=>by
    classical
    induction S using Finset.induction_on with
    | empty=>intro _;exact fc fun _ _ h=>by cases h
    | @insert a S _ ih=>
     intro v
     exact((v a (mem_insert_self a S)).and (ih fun i t=>v i (lC t))).mono fun L ⟨u,C⟩ i t=>
      (mem_insert.mp t).elim (fun e=>e▸u) (C i)
   have v:=w I fun i t=>Filter.not_frequently.mp fun x=>q ⟨i,t,x⟩
   rcases(p.and_eventually v).exists with⟨L,⟨i,t,u⟩,C⟩;exact C i t u
  let g:=o i;let m:ℝ:=1/((I.card:ℝ)*exp d*exp ((g:ℝ)*|b|));have B:0<m:=by positivity
  have n:∀ y:ℝ,0<y→((b-y:ℝ):fW)≤ed c:=fun y s=>by
   refine gC ?_ (by isBoundedDefault)
   have q:∃ᶠ N:ℕ in gf,ofReal (m*exp ((N:ℝ)*b))≤c N:=by
    rw[jr] at l ⊢;intro v;rcases l v with⟨L,w,t⟩;refine⟨L+g,by omega,iF (eM ?_) t⟩
    dsimp only[m];push_cast
    rw[mE,fN,show 1/((I.card:ℝ)*exp d*exp ((g:ℝ)*|b|))* (exp ((L:ℝ)*b)*exp ((g:ℝ)*b))=
      (exp ((L:ℝ)*b)/((I.card:ℝ)*exp d))* (exp ((g:ℝ)*b)/exp ((g:ℝ)*|b|)) by field_simp[j.ne']]
    exact kv (by positivity) ((div_le_one (eE _)).mpr (f8.mpr (eI (le_abs_self b) (eU g))))
   obtain⟨v,w⟩:=jk (max 1 (-log m/y));refine(q.and_eventually (eV (max v 1))).mono fun N ⟨t,T⟩=>?_
   have K:0<N:=by omega
   have E:0<c N:=eO (io.mpr (by positivity)) t;by_cases f:c N=⊤
   · simp only[erealLogDiv,f,↓reduceIte];exact le_top
   · simp only[erealLogDiv,E.ne',f,↓reduceIte,fI];have x:=ga f t;rw[fk (by positivity)] at x
     have D:=ie (by positivity) x;rw[ji B.ne' (eE _).ne',gp] at D;have J:-(y*(N:ℝ))≤log m:=by
      have u:=(gQ s).mp ((fg _ _).trans w);have C:(v:ℝ)≤(N:ℝ):=mw.mpr (le_of_max_le_left T)
      nlinarith only[u,C,s]
     rw[g9 (gB.mpr K)];linarith only[D,J]
  rcases eq_or_ne (ed c) ⊤ with H|F
  · rw[H];exact le_top
  · rcases eq_or_ne (ed c) ⊥ with O|hnb
    · have:=n 1 fr;rw[O] at this;exact absurd this (not_le_of_gt (jN _))
    · have R:((ed c).toReal:fW)=ed c:=EReal.coe_toReal F hnb;rw[←R];refine fI.mpr (gV fun y s=>?_)
      have u:=n y s;rw[←R,fI] at u;linarith only[u]
private lemma da {B : Type*} {X : lP (ℤ → B)} {T : ℕ → e7 B × B} {N : B → ℕ}
 (hT : ea X T N) (hd : ez X T) {d : B} (hg : (fun _ : ℤ => d) ∈ X) (A : fw B) (ew : d ∈ A)
 {J : (ℤ → B) → ℝ} (hH : eB J) : ∃ n : ℕ, dT {x ∈ X | ∀ j : ℤ, x j ∈ A} J ≤ d4 (dQ T n) J d := by
 classical
 have:Nonempty B:=⟨d⟩
 let XA:lP (ℤ→B):={x∈X|∀ j:ℤ,x j∈A};rcases c6 hT A with⟨hP,hl⟩;let M:ℕ:=max 1 (A.sup N)
 have hM1:1≤M:=fm _ _;let PA:fw (e7 B):=(c3 A M).filter fun u=>ex X u
 have U:ex X [d]:=⟨fun _=>d,hg,fun i=>by simp⟩
 have e3:∀ u∈PA,u≠[]:=fun u hu=> fd (by rw[((c4 A M u).mp (eJ.mp hu).1).1];omega)
 have gw:∀ u:e7 B,u∈PA→∃ v:e7 B,
   et T 1 ([d]++v++u):=fun u hu=>by
  rcases hd [d] u (jM _ _) (e3 u hu) U (eJ.mp hu).2 with⟨v,_,e⟩;exact⟨v,e⟩
 have g2:∀ u:e7 B,u∈PA→∃ v:e7 B,
   et T M (u++v++[d]):=fun u hu=>by
  rcases hd u [d] (e3 u hu) (jM _ _) (eJ.mp hu).2 U with⟨v,_,e⟩
  exact⟨v,((c4 A M u).mp (eJ.mp hu).1).1▸e⟩
 rcases(⟨fun u=>if h:u∈PA then fH (gw u h) else [],fun u h=>by simpa[h] using fS (gw u h)⟩:
  ∃ o:e7 B→e7 B,∀ u∈PA,et T 1 ([d]++o u++u)) with⟨o,ho⟩
 rcases(⟨fun u=>if h:u∈PA then fH (g2 u h) else [],fun u h=>by simpa[h] using fS (g2 u h)⟩:
  ∃ I:e7 B→e7 B,∀ u∈PA,et T M (u++I u++[d])) with⟨I,hI⟩
 let E:ℕ→e7 B→ℕ:=fun st z=>
  (dI z.length).sup fun k=>
   if h:k<z.length∧st≤k then
    if W:∃ i:ℕ,(T i).1≠[]∧(T i).1.length≤k ∧
      (z.take k).drop (k-(T i).1.length)=(T i).1∧z.get ⟨k,h.1⟩=(T i).2
    then fH W+1 else 0
   else 0
 obtain⟨n,hnP,hnL,hnR⟩:∃ n:ℕ,hP≤n∧(∀ u∈PA,E 1 ([d]++o u++u)≤n)∧∀ u∈PA,E M (u++I u++[d])≤n:=
  ⟨max hP (max (PA.sup fun u=>E 1 ([d]++o u++u)) (PA.sup fun u=>E M (u++I u++[d]))),fm _ _,
   fun u h=>(fG (f:=fun u=>E 1 ([d]++o u++u)) h).trans ((fm _ _).trans (fg _ _)),
   fun u h=>(fG (f:=fun u=>E M (u++I u++[d])) h).trans ((fg _ _).trans (fg _ _))⟩
 have K:∀{st:ℕ}{z:e7 B} (e:et T st z) (m:E st z≤n) (p:Fin z.length),st≤p.1 →
   ∃ i<n,(T i).1≠[]∧(T i).1.length≤p.1 ∧
    (z.take p.1).drop (p.1-(T i).1.length)=(T i).1∧z.get p=(T i).2:=by
  intro st z e m p hp;have W:=e p hp
  have y:=fG (s:=dI z.length)
   (f:=fun k=>if h:k<z.length∧st≤k then if hex':∃ i:ℕ,(T i).1≠[]∧(T i).1.length≤k ∧
     (z.take k).drop (k-(T i).1.length)=(T i).1∧z.get ⟨k,h.1⟩=(T i).2
    then fH hex'+1 else 0 else 0) (eN.mpr p.2)
  have e:fH W+1≤E st z:=(by simpa only[me (⟨p.2,hp⟩:p.1<z.length∧st≤p.1),me W] using y)
  exact⟨fH W,eO (fE _) (e.trans m),fS W⟩
 have hKL:=fun u h=>K (ho u h) (hnL u h);have hKR:=fun u h=>K (hI u h) (hnR u h);clear K hnL hnR E
 let Ab:fw B:=A∪PA.biUnion (fun u=>(o u).toFinset∪(I u).toFinset)
 let G:ℕ:=1+(PA.sup fun u=>(o u).length)+(PA.sup fun u=>(I u).length)
 rcases hH with⟨C,hC,θ,⟨hN,hF⟩,hf⟩
 let fs:ℝ:=min 0 ((Ab.image fun b=>J (fun _=>b)-C).min' ⟨J (fun _=>d)-C,fC _ (gr _ ew)⟩)
 have d2:∀ x:ℤ→B,x 0∈Ab→fs≤J x:=fun x hx=>by
  have h1:J (fun _=>x 0)-C≤J x:=by
   have:=hf x (fun _=>x 0) rfl 0 fun j e=>by
    simp only[fQ,abs_nonpos_iff] at e;subst e;rfl
   rw[kf,gv] at this;linarith only[(l4.mp this).1]
  exact(lA _ _).trans ((Finset.min'_le _ _ (fC _ hx)).trans h1)
 let an:ℝ:=2*C/(1-θ)-(G:ℝ)*fs+1
 have ht:∀ L≥M,
   dY XA J L≤ofReal (exp an)* ∑ p∈PA,∑ q∈PA,dR (dQ T n) J d (L+(1+(o p).length+(I q).length)):=by
  intro L hL
  have e1:∀ w:{w:e7 B//w.length=L},(∃ x∈XA,dX w.1 x 0)→
    w.1.take M∈PA∧w.1.drop (L-M)∈PA:=fun w ⟨x,⟨y,F⟩,m⟩=>by
   have D:∀ b∈w.1,b∈A:=fun b hb=>by
    rcases gd hb with⟨k,hk,rfl⟩
    have:=m ⟨k,hk⟩;simp only[eP,eC] at this;exact this▸F _
   refine⟨eJ.mpr ⟨(c4 A M _).mpr ⟨by simp[w.2,hL],fun b hb=>D b (List.mem_of_mem_take hb)⟩,
    ⟨x,y,fun i=>by
     have hi:i.1<w.1.length:=by have:=i.2;simp[w.2,hL] at this;omega
     simpa only[eC,gh] using m ⟨i.1,hi⟩⟩⟩,
    eJ.mpr ⟨(c4 A M _).mpr ⟨by simp[w.2];omega,fun b hb=>D b (List.mem_of_mem_drop hb)⟩,
    ⟨dP^[L-M] x,by
     clear m F;induction L-M with
     | zero=>exact y
     | succ r ih=>
      refine(hT.2 _).mpr fun j=>?_
      rcases(hT.2 _).mp ih (j+1) with⟨i,R,e,H⟩;rw[i4]
      exact⟨i,R,fun k=>by
       change(dP^[r] x) (j-((T i).1.length:ℤ)+(k.1:ℤ)+1)=_
       rw[show j-((T i).1.length:ℤ)+(k.1:ℤ)+1 =
        j+1-((T i).1.length:ℤ)+(k.1:ℤ) by omega];exact e k,H⟩,
     fun i=>by
      have hi:L-M+i.1<w.1.length:=by have:=i.2;simp[w.2] at this;omega
      have:=m ⟨L-M+i.1,hi⟩
      simp only[eP,aa,eC,g4] at this ⊢
      rw[←this];congr 1;omega⟩⟩⟩
  let e:e7 B→(ℤ→B):=fun w=>
   let p:=w.take M;let q:=w.drop (L-M)
   a9 ([d]++o p++w++I q)
  have aq:∀ w:e7 B,w.length=L→(∃ x∈XA,dX w x 0)→
    let p:=w.take M;let q:=w.drop (L-M);let P:=L+(1+(o p).length+(I q).length)
    e w∈dQ T n∧dP^[P] (e w)=e w∧e w 0=d ∧ (∀ x∈XA,dX w x 0 → dH J L x≤an-1+dH J P (e w)):=by
   intro w Q ⟨x₀,hx₀,hocc₀⟩ p q P;rcases e1 ⟨w,Q⟩ ⟨x₀,hx₀,hocc₀⟩ with⟨c2,c1⟩;let Z:e7 B:=[d]++o
    p++w++I q;have bq:Z.length=P:=(by simp only[Z,eK,e8,Q];omega);have d1:0<P:=by omega
   have H:dP^[P] (e w)=e w:= bq▸ba Z (by omega)
   have F:∀(r:ℕ) (hr:r<P),e w (r:ℤ)=Z[r]'(bq.symm▸hr):=fun r hr=>by
    change a9 Z (r:ℤ)=_;have hm:((r:ℤ) %
     (Z.length:ℤ)).toNat=r:=(by rw[bq,fT (by omega) (by omega),gc]);have fu:Z.length≠0:=by omega
    simp only[a9,dif_neg fu,hm,eC]
   have hE:e w 0=d:=(by have h0:=F 0 d1;simp only[fQ,Z,i6,List.singleton_append] at h0;exact h0)
   have hv:e w∈dQ T n:=by
    intro j;let r:ℕ:=(j % (P:ℤ)).toNat;have fL:r<P:=by
     have:=fV j (by omega:(0:ℤ)<P)
     have:=fi j (by omega:(P:ℤ)≠0);omega
    suffices ∀ r<P,∃ i<n,ef (T i) (e w) (r:ℤ) by
     have y:∀ s:ℤ,e w (j-s)=e w ((r:ℤ)-s):=fun s=>by
      rw[bb H d1 (j-s),bb H d1 ((r:ℤ)-s)]
      congr 1;rw[iT j s,iT (r:ℤ) s,show(r:ℤ)=j % (P:ℤ) from gj (fi j (by omega)),lQ]
     rcases this r fL with⟨i,hi,R,m,hx⟩
     refine⟨i,hi,R,fun k=>?_,by simpa only[mn] using(y 0).trans hx⟩
     rw[←m k]
     simpa only[show j-((T i).1.length:ℤ)+(k.1:ℤ)= j-(((T i).1.length:ℤ)-(k.1:ℤ)) by omega,
      show(r:ℤ)-((T i).1.length:ℤ)+(k.1:ℤ)=(r:ℤ)-(((T i).1.length:ℤ)-(k.1:ℤ)) by omega]
      using y (((T i).1.length:ℤ)-(k.1:ℤ))
    clear r fL j;intro r fL
    have D:∀(z:e7 B) (off y:ℕ) (fn:y<z.length)
      (O:∀ s (hs:s≤y),e w ((off+s:ℕ):ℤ)=z[s]'(Nat.lt_of_le_of_lt hs fn))
      {i:ℕ} (hi:i<n) (R:(T i).1≠[]) (Y:(T i).1.length≤y)
      (cM:(z.take y).drop (y-(T i).1.length)=(T i).1)
      (cw:z.get ⟨y,fn⟩=(T i).2),
      ∃ i'<n,ef (T i') (e w) (((off+y:ℕ):ℤ)):=by
     intro z off y fn O i hi R Y cM cw;refine⟨i,hi,R,fun k=>?_,by rw[O y f7,←cw];rfl⟩
     have hk:k.1<(T i).1.length:=k.2
     rw[show((off+y:ℕ):ℤ)-((T i).1.length:ℤ)+(k.1:ℤ)= ((off+(y-(T i).1.length+k.1):ℕ):ℤ) by omega,
      O _ (by omega)]
     have O:=fD (fun l=>l[k.1]?) cM
     simp only[List.getElem?_drop,List.getElem?_take,fp (by omega : y-(T i).1.length+k.1<y),
      eG (by omega:y-(T i).1.length+k.1<z.length),
      eG hk,Option.some.injEq] at O
     exact O
    by_cases hU:r=0
    · subst hU;let z:=q++I q++[d];have O:q.length=M:=by simp[q,Q];omega
      have e2:z.length=M+(I q).length+1:=by simp[z,O,li]
      rcases hKR q c1 ⟨M+(I q).length,by rw[e2];exact fE _⟩ (Nat.le_add_right M _)
       with⟨i,hi,R,Y,cM,cw⟩
      have e0:1+(o p).length+(L-M)+(M+(I q).length)=P:=by omega
      rcases D z (1+(o p).length+(L-M)) (M+(I q).length) (by omega)
       (fun s hs=>by
        by_cases V:s=M+(I q).length
        · subst V
          rw[e0,show e w (P:ℤ)=e w 0 from by
           simpa only[aa,eP] using jC H 0,hE]
          simp[z,O]
        · rw[F _ (by omega)];dsimp only[Z,z];by_cases hh:s<M
          · rw[eF (by simp[Q];omega),eH (by simp;omega),eF (by rw[eK,O];omega),
             eF (by rw[O];exact hh),g4]
            congr 1;simp;omega
          · have dq:([d]++o p++w).length=1+(o p).length+L:=(by simp[Q];omega)
            rw[eH (by rw[dq];omega),eF (by rw[eK,O];omega),eH (by rw[O];omega)]
            congr 1;rw[dq,O];omega)
       hi R Y cM cw with⟨i',hI,hm'⟩
      rw[e0] at hm'
      refine⟨i',hI,hm'.1,fun k=>?_,by
       have:=jC H 0;simp only[aa,eP] at this
       exact this.symm.trans hm'.2.2⟩
      have:=jC H (0-((T i').1.length:ℤ)+(k.1:ℤ))
      simp only[aa] at this
      simp only[fQ];rw[←this,show 0-((T i').1.length:ℤ)+(k.1:ℤ)+(P:ℤ)=
       (P:ℤ)-((T i').1.length:ℤ)+(k.1:ℤ) by omega]
      exact hm'.2.1 k
    · by_cases hr1:r<1+(o p).length+M
      · let z:=[d]++o p++p;have hV:p.length=M:=by simp[p,Q,hL]
        have e2:z.length=1+(o p).length+M:=by simp[z,hV];omega
        rcases hKL p c2 ⟨r,by rw[e2];omega⟩ (show 1 ≤ r by omega) with⟨i,hi,R,Y,cM,cw⟩
        have hal:([d]++o p).length=1+(o p).length:=by simp;omega
        simpa only[eP] using D z 0 r (by omega)
         (fun s hs=>by
          simp only[eP];rw[F s (by omega)];have h1:s<([d]++o p++w).length:=by simp[Q];omega
          dsimp only[Z,z];rw[eF h1];by_cases V:s<([d]++o p).length
          · rw[eF V,eF V]
          · rw[eH (not_lt.mp V),eH (not_lt.mp V)];simp[p])
         hi R Y cM cw
      · by_cases hr2:r<1+(o p).length+L
        · let t:=r-(1+(o p).length);rcases hl hx₀ (t:ℤ) with⟨i,hS,R,fv,hA⟩
          have hR:(T i).1.length≤M:=((hT.1 i).2.trans (fG (hA▸hx₀.2 (t:ℤ)))).trans (fg _ _)
          refine⟨i,eO hS hnP,R,fun k=>?_,?_⟩
          · have hk:=k.2
            rw[←fv k,show(r:ℤ)-((T i).1.length:ℤ)+(k.1:ℤ)=
             ((r-(T i).1.length+k.1:ℕ):ℤ) by omega,F _ (by omega)]
            dsimp only[Z];rw[eF (by simp[Q];omega),eH (by simp;omega)];have V:=hocc₀ ⟨t-(T
             i).1.length+k.1,by omega⟩;simp only[eP,eC] at V;rw[show(t:ℤ)-((T
             i).1.length:ℤ)+(k.1:ℤ)= ((t-(T i).1.length+k.1:ℕ):ℤ) by omega,V];congr 1;simp;omega
          · rw[F r fL];dsimp only[Z]
            rw[eF (by simp[Q];omega),eH (by simp;omega)];have V:=hocc₀ ⟨t,by omega⟩
            simp only[eP,eC] at V;rw[←hA,V];congr 1;simp;omega
        · let z:=q++I q++[d];have O:q.length=M:=by simp[q,Q];omega
          have e2:z.length=M+(I q).length+1:=by simp[z,O,li]
          let y:=r-(1+(o p).length+(L-M));rcases hKR q c1 ⟨y,by rw[e2];omega⟩ (show M≤y by omega)
           with⟨i,hi,R,Y,cM,cw⟩;have e0:1+(o p).length+(L-M)+y=r:=by omega
          simpa only[e0] using D z (1+(o p).length+(L-M)) y (by simp[z,O];omega)
           (fun s hs=>by
            rw[F _ (by omega)];dsimp only[Z,z];by_cases hh:s<M
            · rw[eF (by simp[Q];omega),eH (by simp;omega),eF (by rw[eK,O];omega),
               eF (by rw[O];exact hh),g4]
              congr 1;simp;omega
            · have dq:([d]++o p++w).length=1+(o p).length+L:=(by simp[Q];omega)
              rw[eH (by rw[dq];omega),eF (by rw[eK,O];omega),eH (by rw[O];omega)]
              congr 1;rw[dq,O];omega)
           hi R Y cM cw
   refine⟨hv,H,hE,fun x hx m=>?_⟩
   let off:=1+(o p).length
   have O:dH J L x-∑ t∈dI L,J (dP^[off+t] (e w))≤
     2*C/(1-θ):=
    c7 hC.le hN hF hf x (e w) L off fun u D=>by
     have y:=m ⟨u,by rwa[Q]⟩;simp only[eP,eC] at y;rw[y,F _ (by omega)];dsimp only[Z]
     rw[eF (by simp[Q];omega),eH (by simp;omega)];congr 1;dsimp[off];omega
   have y:∀ r<P,e w (r:ℤ)∈Ab:=fun r hr=>by
    rw[F r hr];have D:Z[r]'(by rwa[bq])∈Z:=f4 _;simp only[Z,l2,lf] at D
    rcases D with((he0|hvL)|hw_m)|hvR
    · exact he0▸gr _ ew
    · exact gZ _ (eZ.mpr ⟨p,c2,gr _ (kF.mpr hvL)⟩)
    · rcases gd hw_m with⟨k,hk,R⟩;rw[←R]
      have:=m ⟨k,hk⟩;simp only[eP,eC] at this;exact gr _ (this▸hx.2 _)
    · exact gZ _ (eZ.mpr ⟨q,c1,gZ _ (kF.mpr hvR)⟩)
   have V:((P-L:ℕ):ℝ)*fs ≤
     dH J P (e w)-∑ t∈dI L,J (dP^[off+t] (e w)):=
    c8 (e w) (off:=off) (rlen:=(I q).length) (by
     change L+(1+(o p).length+(I q).length)=1+(o p).length+L+(I q).length
     omega)
     (fun r hr=>d2 _ (by
      simp only[aa,eP];exact y r (by omega)))
     (fun r hr=>d2 _ (by
      simp only[aa,eP];exact y _ (by omega)))
   have R:P-L≤G:=by
    have h1:(o p).length≤PA.sup fun u=>(o u).length:= fG (f:=fun u=>(o u).length) c2;have h2:(I
     q).length≤PA.sup fun u=>(I u).length:= fG (f:=fun u=>(I u).length) c1;dsimp only[P,G];omega
   have D:(G:ℝ)*fs≤((P-L:ℕ):ℝ)*fs:= mul_le_mul_of_nonpos_right (by exact_mod_cast R) (lk _ _)
   dsimp only[an];linarith only[O,V,D]
  have H:dY XA J L ≤
    ∑ p∈PA,∑ q∈PA,∑' w:{w:e7 B//w.length=L},
     if w.1.take M=p∧w.1.drop (L-M)=q then dU XA J w.1 else 0:=by
   have y:∀(S:fw (e7 B)) (g:e7 B→{w:e7 B//w.length=L}→ic),(∑ c∈S,∑' w,g c w)=∑' w,∑ c∈S,g c w:=by
    intro S g;induction S using Finset.induction_on with
    | empty=>simp
    | @insert a S ha ih=>simp_rw[mr ha];rw[ih,ENNReal.tsum_add]
   conv_rhs=>arg 2;ext p;rw[y]
   rw[y];refine fA fun w=>?_
   by_cases W:∃ x∈XA,dX w.1 x 0
   · rcases e1 w W with⟨hp,D⟩;exact cX PA hp D (dU XA J w.1)
   · have h0:dU XA J w.1=0:= fB (fx fun x=>fx fun hx=>fx fun m=> (W ⟨x,hx,m⟩).elim) ke
     dsimp only[dU] at h0;simp only[h0,zero_le]
  refine H.trans ?_;rw[gP];refine e4 fun p _=>?_
  rw[gP];refine e4 fun q _=>?_
  dsimp only[dR,gurevichPartition];rw[←f2];let P:=L+(1+(o p).length+(I q).length)
  let hM:={w:{w:e7 B//w.length=L}// (w.1.take M=p∧w.1.drop (L-M)=q)∧∃ x∈XA,dX w.1 x 0}
  let hy:hM→{z:ℤ→B//z∈dQ T n∧dP^[P] z=z∧z 0=d}:=
   fun⟨w,⟨hp,D⟩,W⟩=>
    let hm:=aq w.1 w.2 W
    have y:L+(1+(o (w.1.take M)).length+(I (w.1.drop (L-M))).length)=P:=(by rw[hp,D])
    ⟨e w.1,hm.1,y▸hm.2.1,hm.2.2.1⟩
  have hB:gJ hy:=fun⟨y,⟨Y,W⟩,_⟩ ⟨F,⟨R,hn⟩,_⟩ he=>by
   have hz:=fD Subtype.val he;refine f6 (f6 (fa (y.2.trans F.2.symm) fun t h5 ht2=>?_))
   have htL:t<L:=by rwa[y.2] at h5
   let off:=1+(o p).length;have V:=jC hz (((off+t:ℕ):ℤ))
   have D:∀(w:e7 B) (hw:w.length=L),
     w.take M=p→w.drop (L-M)=q→e w (((off+t:ℕ):ℤ))=w[t]'(by omega):=by
    intro w hw O h4;dsimp only[e];rw[O,h4];let Z:=[d]++o p++w++I q
    have h3:Z.length=P:=by simp[Z,hw];omega
    have hm:(((off+t:ℕ):ℤ) % (Z.length:ℤ)).toNat=off+t:=(by rw[h3,fT (by omega) (by omega),gc])
    have fu:Z.length≠0:=by omega
    dsimp only[a9];rw[dif_neg fu];simp only[eC];have hZ:([d]++o p).length=off:=by simp[off];omega
    exact cW ([d]++o p) w (I q) (hm.trans (by rw[hZ])) (by omega)
   rw[←D y.1 y.2 Y W,←D F.1 F.2 R hn];exact V
  have O:(∑' w:{w:e7 B//w.length=L},if w.1.take M=p∧w.1.drop (L-M)=q then dU XA J w.1 else 0)=
    ∑' s:hM,dU XA J s.1.1:=by
   symm
   exact(tsum_subtype {w:{w:e7 B//w.length=L} | (w.1.take M=p∧w.1.drop (L-M)=q)∧∃ x∈XA,dX w.1 x 0}
    (fun w=>dU XA J w.1)).trans (by
   refine mt fun w=>?_
   simp only[kU,fj];by_cases h1:w.1.take M=p∧w.1.drop (L-M)=q
   · by_cases h2:∃ x∈XA,dX w.1 x 0
     · simp only[h1,h2,and_self,↓reduceIte]
     · have h0:dU XA J w.1=0:=by
        dsimp only[dU,wordWeight];exact fB (fx fun x=>fx fun hx=>fx fun m=> (h2 ⟨x,hx,m⟩).elim) ke
       simp only[h1,h2,and_false,and_self,↓reduceIte,h0]
   · simp only[h1,false_and,↓reduceIte])
  rw[f2,O,←f2]
  have D:=fe hB (fun z=>ofReal (exp an)*ofReal (exp (dH J P z.1)));refine(fA fun s=>?_).trans D
  rw[←fl (eE _).le,←fN];refine fx fun x=>fx fun hx=>fx fun m=>?_
  rw[s.1.2];have hb:dH J L x≤an-1+dH J P (e s.1.1):=by
   have h0:=(aq s.1.1 s.1.2 s.2.2).2.2.2 x hx m;rwa[s.2.1.1,s.2.1.2] at h0
  have Z:(hy s).1=e s.1.1:=by rcases s with⟨_,⟨_,_⟩,_⟩;rfl
  rw[Z];exact eM (f8.mpr (by linarith only[hb]))
 refine⟨n,?_⟩
 by_cases ho:PA.Nonempty
 · exact c9 (ho.product ho) (fun e=>1+(o e.1).length+(I e.2).length)
    fun L hL=>(ht L hL).trans_eq (fD (ofReal (exp an)*·) (Finset.sum_product' PA PA fun p q=>
      dR (dQ T n) J d (L+(1+(o p).length+(I q).length))).symm)
 · have hD:dT XA J=⊥:=by
    have V:∀ᶠ L in gf,ec (dY XA J L) L=⊥:=
     (eV M).mono fun L hL=>by
      have h0:dY XA J L=0:=by
       refine ENNReal.tsum_eq_zero.mpr fun w=>?_
       refine fB (fx fun x=>fx fun hx=>fx fun m=> False.elim (ho ⟨w.1.take M,eJ.mpr
         ⟨(c4 A M _).mpr ⟨by rw[gk,w.2];omega,fun a ha=>by
          rcases gd (List.mem_of_mem_take ha) with⟨k,hk,rfl⟩
          have:=m ⟨k,hk⟩;simp only[eP,eC] at this
          exact this▸hx.2 _⟩,
         ⟨x,hx.1,fun i=>by
          have hI:i.1<min M w.1.length:=by simpa only[gk] using i.2
          have Q:w.1.length=L:=w.2
          have:=m ⟨i.1,by omega⟩
          simpa only[eC,gh] using this⟩⟩⟩)) ke
      simp only[erealLogDiv,h0,↓reduceIte]
    dsimp only[dT,topPressure,ed,growthRate];rw[Filter.limsup_congr V,Filter.limsup_const]
   rw[hD];exact ke
/-- Sharp hereditary eight-way pressure coincidence and existence of equilibrium states: for every
nonempty hereditary locally finite-memory subshift `X ⊆ ℤ → α` obeying Kempton's forbidden-word,
symbol-wise bounded-memory transition, and strong history-free mixing hypotheses and every locally
Hölder strongly one-symbol summable potential `φ`, the lower Gurevich and topological limits, the
intrinsic periodic, return, and topological pressures, the upper Gurevich and topological limits,
and the variational pressure all coincide and are strictly less than `⊤`. -/
theorem hereditary_seven_way_coincidence {α : Type*} [Countable α] [Nonempty α] [DecidableEq α]
    [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {X : Set (ℤ → α)} {F : ℕ → List α} {T : ℕ → List α × α} {N : α → ℕ} {a₀ : α}
    (hne : X.Nonempty) (hF : IsForbiddenPresentation X F)
    (hT : IsTransitionPresentation X T N) (hmix : IsStronglyTransitionMixing X T)
    (hher : IsHereditaryAt X a₀) {φ : (ℤ → α) → ℝ}
    (hH : IsLocallyHolder φ) (hsum : IsStronglyOneSummable φ) :
    let P := variationalPressure X φ
    Tendsto (fun n : ℕ => topPressure (lowerShift T n) φ) atTop (nhds P) ∧
      Tendsto (fun n : ℕ => gurevichPressure (lowerShift T n) φ) atTop (nhds P) ∧
      Tendsto (fun n : ℕ => gurevichPressure (upperShift F n) φ) atTop (nhds P) ∧
      Tendsto (fun n : ℕ => topPressure (upperShift F n) φ) atTop (nhds P) ∧
      (⨆ n : ℕ, topPressure (lowerShift T n) φ) = (⨅ n : ℕ, gurevichPressure (upperShift F n) φ) ∧
      gurevichPressure X φ = P ∧
      returnGurevichPressure X φ = P ∧
      topPressure X φ = P ∧
      P < ⊤ ∧
      (⊥ < P → ∃ μ : Measure (ℤ → α), IsEquilibriumState X φ μ) := by
 intro P;have nh:=cv hH;have cM:=cu nh;have U:=ct hsum;have M:=mN hF hsum nh;have J:=mI φ hF hT
 rcases hne with⟨nD,nm⟩;have m7:(fun _:ℤ=>a₀)∈X:=by
  convert hher {a₀} (mem_singleton_self a₀) nD nm using 1
  ext j;simp only[clampConfig,j7];split_ifs with h<;>simp[h]
 have fs:P≤⨆ n:ℕ,dN (dQ T n) φ:=by
  by_cases hp:⊥<P
  · rcases M.2.2.2.2 hp with⟨μ,Y,e2,nl⟩
    have:eY μ:=Y.1
    have m2:eg μ<⊤:=((mJ X U).1 μ Y e2).1
    obtain⟨h4,hy⟩:∃ r:ℝ,ej X φ=(r:fW):=⟨P.toReal,(EReal.coe_toReal M.2.2.2.1.ne hp.ne').symm⟩
    have m1:(eg μ).toReal+∫ x,φ x ∂μ=h4:=by
     dsimp only[ej] at hy;rw[hy,(j4 m2.ne).symm,←my,EReal.coe_eq_coe_iff] at nl;exact nl
    have hf:∀{y:fW}{b:ℝ},(∀ ε>(0:ℝ),((b-ε:ℝ):fW)≤y)→(b:fW)≤y:=by
     intro y b hh;induction y using EReal.rec with
     | top=>exact le_top
     | bot=>exact absurd (hh 1 fr) (not_le_of_gt (jN _))
     | coe r=>
      exact fI.mpr (gV fun ε l=>by linarith[fI.mp (hh ε l)])
    change ej X φ≤_;rw[hy];refine hf fun ε l=>?_
    have nz:0<ε/2:=half_pos l;obtain⟨ni,t⟩:=exists_surjective_nat α;let Ak:ℕ→fw α:=fun k=>insert a₀
     ((dI k).image ni);have q:∀ k,a₀∈Ak k:=fun k=>mem_insert_self a₀ _;rcases hH with⟨C,hC,θ,nW,mZ⟩
    have Q:∀ k x,|φ (dZ a₀ (Ak k) x)| ≤
      |φ x|+|φ (fun _=>a₀)|+C:=fun k x=>by
     by_cases hx:x 0∈Ak k
     · have h0:dZ a₀ (Ak k) x 0=x 0:=by simp[clampConfig,hx]
       have hd:=mZ (dZ a₀ (Ak k) x) x h0 0 fun j hj=>by
        simp only[fQ,abs_nonpos_iff] at hj;subst hj;exact h0
       rw[kf,gv] at hd
       have:=(abs_sub_abs_le_abs_sub _ _).trans hd
       linarith only[this,lM (φ (fun _=>a₀))]
     · have h0:dZ a₀ (Ak k) x 0=a₀:=by simp[clampConfig,hx]
       have hd:=mZ (dZ a₀ (Ak k) x) (fun _=>a₀) h0 0 fun j hj=>by
        simp only[fQ,abs_nonpos_iff] at hj;subst hj;exact h0
       rw[kf,gv] at hd
       have:=(abs_sub_abs_le_abs_sub _ _).trans hd
       linarith only[this,lM (φ x)]
    have l:∀ A:fw α,Measurable (dZ a₀ A):=fun A=>
     measurable_pi_iff.mpr fun j=>Measurable.ite (A.finite_toSet.measurableSet.preimage (gl j))
      (gl j) measurable_const
    have hS:Tendsto (fun k:ℕ=>∫ x,φ (dZ a₀ (Ak k) x) ∂μ) gf
      (nhds (∫ x,φ x ∂μ)):=
     cJ (fun x=>|φ x|+|φ (fun _=>a₀)|+C)
      (fun k=>(cM.measurable.comp (l (Ak k))).aestronglyMeasurable)
      ((e2.norm.add (g0 _)).add (g0 _))
      (fun k=>fc fun x=>by
       rw[lK];exact Q k x)
      (fc fun x=>cM.continuousAt.tendsto.comp
       (tendsto_pi_nhds.mpr fun j=>tendsto_atTop_of_eventually_const
        (i₀:=fH (t (x j))+1) fun k W=>by
         have o:x j∈Ak k:=lC (ff.mpr ⟨fH (t (x j)),eN.mpr (by omega),fS (t (x j))⟩)
         simp only[clampConfig,o,↓reduceIte]))
    have mP:dW μ 1≠⊤:=(by rcases U with⟨s,cw,hs⟩;exact(a2 Y e2 (fR fz (aW X cw hs 1))).1)
    have gn:Summable (fun a:α=>dJ (μ.real (dG [a]))):=by
     let G:α→{w:e7 α//w.length=1}:=fun a=>⟨[a],rfl⟩
     have o:gJ G:=fun _ _ h=>(List.cons.inj (fD Subtype.val h)).1
     have E:(∑' a:α,ofReal (dJ (μ.real (dG [a]))))≠⊤:=
      fR mP (fe o (fun w=>ofReal (dJ (μ.real (dG w.1)))))
     simpa only[fk (f3 fh gy)] using lh E
    have E:HasSum (fun a:α=>μ.real (dG [a])) 1:=by
     have V:Pairwise (Function.onFun Disjoint fun a:α=>dG [a]):=fun mV mX hne=>
      ij.mpr fun x (O:dX [mV] x 0) (R:dX [mX] x 0)=>hne (by
       have G:x 0=mV:=by simpa using O ⟨0,jY⟩
       have o:x 0=mX:=by simpa using R ⟨0,jY⟩
       exact G.symm.trans o)
     have nx:(⋃ a:α,dG [a])=er:=by
      ext x;simp only[iN,Set.mem_univ,iff_true];exact⟨x 0,fun i=>by simp⟩
     have mS:(∑' a:α,μ (dG [a]))=1:=(by rw[←lx V fun a=>ar [a],nx,measure_univ]);have hh:=kB (mS▸mf)
     rw[←kk (fun a=>iQ μ _),mS,k9] at hh;simpa only[gL] using hh
    have hl:Tendsto (fun k:ℕ=> (∑' a:{a:α//a∉Ak k},dJ (μ.real (dG [a.1])))+ (dJ (μ.real (dG [a₀]))-
        dJ (μ.real (dG [a₀])+ ∑' a:{a:α//a∉Ak k},μ.real (dG [a.1])))) gf (nhds 0):=by
     have o:∀{g:α→ℝ},(∀ a,0≤g a)→Summable g →
       Tendsto (fun k:ℕ=>∑' a:{a:α//a∉Ak k},g a.1) gf (nhds 0):=by
      intro g G K;rw[gH];refine⟨fun z hz=>fc fun _=> eO hz (jH fun _=>G _),fun z hz=>?_⟩
      have h9:=K.hasSum;rw[HasSum,SummationFilter.unconditional_filter] at h9
      obtain⟨B,Z⟩:=((gH.mp h9).1 ((∑' a,g a)-z) (by linarith)).exists;let I:=B.sup fun b=>fH (t b)+1
      refine(eV I).mono fun k W=>?_
      have ew:B⊆Ak k:=fun b hb=>lC (ff.mpr ⟨fH (t b),eN.mpr (eO (fE _)
        ((fG (f:=fun b=>fH (t b)+1) hb).trans W)),
        fS (t b)⟩)
      have np:=eQ ew fun a _ _=>G a;have hg:(∑ a∈Ak k,g a)+(∑' a:{a:α//a∉Ak k},g a.1)=∑' a:α,g a:=
       K.sum_add_tsum_compl (s:=Ak k);linarith only[Z,np,hg]
     have K:=o (fun _=> f3 fh gy) gn;have I:=o (fun _=>fh) E.summable
     have G:Tendsto (fun k:ℕ=>dJ (μ.real (dG [a₀]))- dJ (μ.real (dG [a₀])+
        ∑' a:{a:α//a∉Ak k},μ.real (dG [a.1]))) gf (nhds 0):=by
      have O:Tendsto (fun k:ℕ=>μ.real (dG [a₀])+ ∑' a:{a:α//a∉Ak k},μ.real (dG [a.1])) gf
        (nhds (μ.real (dG [a₀])+0)):=ft.add I
      rw[gq] at O
      have R:Tendsto (fun k:ℕ=>dJ (μ.real (dG [a₀])+ ∑' a:{a:α//a∉Ak k},μ.real (dG [a.1]))) gf
        (nhds (dJ (μ.real (dG [a₀])))):=
       Real.continuous_negMulLog.continuousAt.tendsto.comp O
      have h3:Tendsto (fun _:ℕ=>dJ (μ.real (dG [a₀]))) gf (nhds (dJ (μ.real (dG [a₀])))):=ft
      simpa only[jq] using h3.sub R
     simpa only[gq] using K.add G
    obtain⟨k,nf,hZ⟩:∃ k:ℕ,∫ x,φ x ∂μ-ε/2<∫ x,φ (dZ a₀ (Ak k) x) ∂μ ∧
      (∑' a:{a:α//a∉Ak k},dJ (μ.real (dG [a.1])))+
       (dJ (μ.real (dG [a₀]))- dJ (μ.real (dG [a₀])+ ∑' a:{a:α//a∉Ak k},μ.real (dG [a.1])))<ε/2:=
     (((gH.mp hS).1 _ (by linarith)).and ((gH.mp hl).2 (ε/2) nz)).exists
    let A:=Ak k;let XA:lP (ℤ→α):={x∈X|∀ j:ℤ,x j∈A};let G:g7 (ℤ→α):=Measure.map (dZ a₀ A) μ
    have g2:eY G:=⟨by rw[fY (l A) jQ,kE,measure_univ]⟩;have bq:ek XA G:=by
     refine⟨g2,?_,?_⟩
     · rw[fY (l A) (by
        have O:XA=X∩⋂ j:ℤ,(fun x:ℤ→α=>x j)⁻¹'(A:lP α):=(by ext x;simp[XA]);have o:=(mH hF hT).1
        rw[O];exact(o.measurableSet.inter (kG fun j=>
         A.finite_toSet.measurableSet.preimage (gl j))).compl)]
       refine jw (fun x hx o=>hx ⟨hher A (q k) x o,fun j=>?_⟩) Y.2.1
       simp only[clampConfig];split_ifs with h
       · exact h
       · exact q k
     · rw[jX ac (l A),show dP∘dZ a₀ A=dZ a₀ A∘dP from rfl,←jX (l A) ac,Y.2.2]
    have Z:gi φ G:=by
     dsimp only[gi];rw[integrable_map_measure cM.aestronglyMeasurable (l A).aemeasurable]
     exact((e2.norm.add (g0 |φ (fun _=>a₀)|)).add (g0 C)).mono'
      (cM.measurable.comp (l A)).aestronglyMeasurable
      (fc fun x=>by rw[lK];exact Q k x)
    have m6:∫ x,φ x ∂μ-ε/2≤∫ x,φ x ∂G:=by
     rw[integral_map (l A).aemeasurable cM.aestronglyMeasurable];exact nf.le
    let π:α→α:=fun a=>if a∈A then a else a₀;have ns:(eg μ).toReal-ε/2≤(eg G).toReal:=by
     have mR:eg G<⊤:=((mJ XA U).1 G bq Z).1
     suffices ∀ L:ℕ,1≤L →
       (dW μ L).toReal-(L:ℝ)*(ε/2)≤(dW G L).toReal by
      have o:ofReal ((eg μ).toReal-ε/2)≤eg G:=by
       refine le_iInf fun⟨L,hL⟩=>?_
       have W:(0:ℝ)<(L:ℝ):=gB.mpr hL;have K:=this L hL
       have I:(eg μ).toReal≤(dW μ L).toReal/(L:ℝ):=by
        rcases U with⟨s,cw,hs⟩;have n1:=(a2 Y e2 (fR fz (aW X cw hs L))).1
        have n8:dW μ L/(L:ic)≠⊤:= la n1 (iZ.mpr hL.ne')
        have hm:=ga n8 (iInf_le (fun m:{m:ℕ//0<m}=> dW μ m.1/(m.1:ic)) ⟨L,hL⟩);rwa[lb,iK] at hm
       rcases U with⟨s,cw,hs⟩;have nJ:=(a2 bq Z (fR fz (aW XA cw hs L))).1
       have nG:dW G L/(L:ic)≠⊤:= la nJ (iZ.mpr hL.ne');rw[←hY nG,lb,iK];refine eM ((g9 W).mpr ?_)
       have n6:=(g9 W).mp I;nlinarith only[K,n6,W]
      have ht:=ga mR.ne o;by_cases I:0≤(eg μ).toReal-ε/2
      · rwa[fk I] at ht
      · linarith only[not_le.mp I,lD (a:=eg G)]
     intro L hL;have h7:(dW G L).toReal =∑ v∈c3 A L,dJ (G.real (dG v)):=by
      have I:dW G L =
        ∑ v∈cO (c3 A L) L (fun u hu=>((c4 A L u).mp hu).1),ofReal (dJ (G.real (dG v.1))):=
       lm fun w K=>by
        have o:w.1∉c3 A L:=fun hw=>K (cP.mpr hw);rw[c4] at o;have h0:G (dG w.1)=0:=by
         rw[fY (l A) (ar w.1)]
         have W:dZ a₀ A⁻¹'dG w.1=∅:=
          Set.eq_empty_of_forall_notMem fun x hx=>o ⟨w.2,fun b hb=>by
           rcases gd hb with⟨i,hi,rfl⟩
           have:=hx ⟨i,hi⟩
           simp only[eP,eC,clampConfig] at this;rw[←this];split_ifs with h
           · exact h
           · exact q k⟩
         simp only[W,measure_empty]
        simp only[gL,h0,j9,gA,ka]
      rw[I,←fF fun _ _=> f3 fh gy,fk (fK fun _ _=> f3 fh gy)]
      exact cQ (c3 A L) L _ fun u=>dJ (G.real (dG u))
     rcases U with⟨s,cw,hs⟩;have hI:dW μ L≠⊤:=(a2 Y e2 (fR fz (aW X cw hs L))).1
     let fL:{w:e7 α//w.length=L}→ℝ:=fun w=>dJ (μ.real (dG w.1))
     have m3:HasSum fL (dW μ L).toReal:=by
      have hh:=kB hI
      have I:(fun w:{w:e7 α//w.length=L}=> (ofReal (dJ (μ.real (dG w.1)))).toReal)=fL:=
       funext fun w=>fk (f3 fh gy)
      rw[←kk (fun _=>fz)] at hh;rwa[I] at hh
     let pL:{w:e7 α//w.length=L}→ℝ:=fun w=>μ.real (dG w.1);have nS:HasSum pL 1:=by
      have:=(measure_univ (μ:=μ))
      have mS:=bi (μ:=μ) L;have hh:=kB (show(∑' w:{w:e7 α//w.length=L},μ (dG w.1))≠⊤ by
       rw[mS];exact mf);rw[←kk (fun _=>iQ μ _),mS,k9] at hh;simpa only[pL,gL] using hh
     let o:ℕ→fw α:=fun N=>A∪(dI N).image ni;let I:ℕ→g7 (ℤ→α):=fun N=>Measure.map (dZ a₀ (o N)) μ
     let K:ℝ:=
      (∑' a:{a:α//a∉A},dJ (μ.real (dG [a.1])))+
       (dJ (μ.real (dG [a₀]))- dJ (μ.real (dG [a₀])+ ∑' a:{a:α//a∉A},μ.real (dG [a.1])))
     have hV:∀ N:ℕ,(∑ w∈c3 (o N) L,dJ ((I N).real (dG w)))- (dW G L).toReal ≤
       (L:ℝ)*(K+(dJ (μ.real (dG [a₀])+ ∑' a:{a:α//a∉o N},μ.real (dG [a.1]))-
        dJ (μ.real (dG [a₀])))):=fun N=>by
      have:eY (I N):=⟨by rw[fY (l (o N)) jQ,kE,measure_univ]⟩
      let W:=c3 (o N) L;have h6:∑ w∈W,(I N).real (dG w)=1:=by
       have V:iC (↑W) (dG (α:=α)):=
        fun fn O fv R hne=>ij.mpr fun x mY mQ=>hne
         (jF (((c4 _ L fn).mp O).1.trans ((c4 _ L fv).mp R).1.symm) fun i hE hn=>by
          rw[←mY ⟨i,hE⟩,←mQ ⟨i,hn⟩])
       rw[←i9 V fun w _=>ar w,gL,fY (l (o N)) (W.measurableSet_biUnion fun w _=>ar w)]
       have nx:dZ a₀ (o N)⁻¹'(⋃ w∈W,dG w)=er:=
        Set.eq_univ_of_forall fun x=>kw
         ((c4 (o N) L _).mpr ⟨av _ 0 L,fun b hb=>by
          rcases gd hb with⟨i,hi,rfl⟩;simp only[a3,eP,clampConfig];split_ifs with h
          · exact h
          · exact gr _ (q k)⟩)
         (aw _ 0 L)
       rw[nx,measure_univ,k9]
      have ew:=cF W L (fun w hw=>((c4 (o N) L w).mp hw).1)
       (p:=fun w=>(I N).real (dG w)) (fun _ _=>fh)
       h6 π a₀
      have hA:∀ v∈c3 A L,∑ w∈W with w.map π=v,(I N).real (dG w)=G.real (dG v):=by
       intro v hv
       have V:iC (↑(W.filter fun w=>w.map π=v))
         (dG (α:=α)):=
        fun fn O fv R hne=>ij.mpr fun x mY mQ=>hne
         (jF (((c4 _ L fn).mp (eJ.mp O).1).1.trans
          ((c4 _ L fv).mp (eJ.mp R).1).1.symm) fun i hE hn=>by
          rw[←mY ⟨i,hE⟩,←mQ ⟨i,hn⟩])
       rw[←i9 V fun w _=>ar w];have nB:G (dG v)=(I N) (⋃ w∈W.filter (fun w=>w.map π=v),dG w):=by
        rw[fY (l A) (ar v),fY (l (o N)) ((W.filter _).measurableSet_biUnion fun w _=>ar w)]
        congr 1;ext x;simp only[gS,iN,eJ];have nA:=((c4 A L v).mp hv).1
        have d2:∀ j:ℤ,π (dZ a₀ (o N) x j)=dZ a₀ A x j:=by
         intro j;simp only[π,clampConfig];by_cases O:x j∈A
         · have n5:x j∈o N:=gr _ O;simp only[O,n5,↓reduceIte]
         · by_cases R:x j∈o N
           · simp only[O,R,↓reduceIte]
           · simp only[O,R,↓reduceIte];exact fp (q k)
        constructor
        · intro hx;let w:=au (dZ a₀ (o N) x) 0 L
          refine⟨w,⟨(c4 (o N) L w).mpr ⟨av _ 0 L,fun b hb=>by
            rcases gd hb with⟨i,hi,rfl⟩;simp only[w,a3,eP,clampConfig];split_ifs with h
            · exact h
            · exact gr _ (q k)⟩,
           fa (by simp[w,av,nA]) fun i hE hn=>by
            simp only[kM,w,a3,eP,d2]
            simpa only[eP,eC] using hx ⟨i,hn⟩⟩,
           aw _ 0 L⟩
        · rintro⟨w,⟨nt,n7⟩,hocc⟩ ⟨i,hi⟩
          have nc:=((c4 (o N) L w).mp nt).1
          have:=hocc ⟨i,by omega⟩
          simp only[eP,eC] at this ⊢
          have no:v[i]'hi=(w.map π)[i]'(by rw[List.length_map,nc,←nA];exact hi):=by
           congr 1;exact n7.symm
          rw[←d2,this,no,kM]
       simp only[gL,nB]
      have nq:∑ v∈W.image (List.map π),dJ (∑ w∈W with w.map π=v,(I N).real (dG w))=
        (dW G L).toReal:=by
       rw[h7]
       have d1:W.image (List.map π)⊆c3 A L:=fun v hv=>by
        rcases ff.mp hv with⟨w,hw,rfl⟩
        exact(c4 A L _).mpr
         ⟨by simp[((c4 (o N) L w).mp hw).1],fun b hb=>by
          rcases kn.mp hb with⟨a,_,rfl⟩;dsimp only[π];split_ifs with h
          · exact h
          · exact q k⟩
       rw[←sum_subset d1 fun v hv n0=>by
        rw[←hA v hv,ki fun w hw=>absurd (ff.mpr ⟨w,(eJ.mp hw).1,(eJ.mp hw).2⟩) n0];exact gA]
       exact eS rfl fun v hv=>fD dJ (hA v (d1 hv))
      have nn:∀ r∈dI L,
        (∑ a∈W.image (fun w=>w.getD r a₀),dJ (∑ w∈W with w.getD r a₀=a,(I N).real (dG w)))-
        (∑ b∈W.image (fun w=>π (w.getD r a₀)),dJ (∑ w∈W with π (w.getD r a₀)=b,(I N).real (dG w)))≤
        K+(dJ (μ.real (dG [a₀])+ ∑' a:{a:α//a∉o N},μ.real (dG [a.1]))-
         dJ (μ.real (dG [a₀]))):=fun r hr=>by
       have nu:r<L:=eN.mp hr
       have nC:∀ a∈o N,
         ∑ w∈W with w.getD r a₀=a,(I N).real (dG w)=
          if a=a₀ then μ.real (dG [a₀])+ ∑' c:{c:α//c∉o N},μ.real (dG [c.1])
          else μ.real (dG [a]):=fun a ha=>by
        have V:iC (↑(W.filter fun w=>w.getD r a₀=a))
          (dG (α:=α)):=
         fun fn O fv R hne=>ij.mpr fun x mY mQ=>hne
          (jF (((c4 _ L fn).mp (eJ.mp O).1).1.trans
           ((c4 _ L fv).mp (eJ.mp R).1).1.symm) fun i hE hn=>by
           rw[←mY ⟨i,hE⟩,←mQ ⟨i,hn⟩])
        rw[←i9 V fun w _=>ar w,gL,fY (l (o N)) ((W.filter _).measurableSet_biUnion fun w _=>ar w)]
        have nQ:dZ a₀ (o N) ⁻¹' (⋃ w∈W.filter (fun w=>w.getD r a₀=a),dG w)=
          dP^[r]⁻¹'(dZ a₀ (o N)⁻¹'dG [a]):=by
         ext x;simp only[gS,iN,eJ];constructor
         · rintro⟨w,⟨nt,g1⟩,hocc⟩ ⟨i,hi⟩
           have nV:i=0:=by simp only[e8] at hi;omega
           subst nV;have nc:=((c4 _ L w).mp nt).1
           have:=hocc ⟨r,by omega⟩
           simp only[eP,eC,aa,fQ,clampConfig] at this ⊢;simp only[eR]
           rw[this,←g1,eD,eG (by omega),eT]
         · intro hx;let w:=au (dZ a₀ (o N) x) 0 L
           refine⟨w,⟨(c4 (o N) L w).mpr ⟨av _ 0 L,fun b hb=>by
             rcases gd hb with⟨i,hi,rfl⟩;simp only[w,a3,eP,clampConfig];split_ifs with h
             · exact h
             · exact gr _ (q k)⟩,?_⟩,
            aw _ 0 L⟩
           have h0:=hx ⟨0,by simp⟩;simp only[fQ,eP,eC,eR] at h0
           rw[eD,eG (by rw[av];exact nu),eT,a3,eP];simpa only[clampConfig,aa,eP] using h0
        have m8:∀ m:ℕ,Measure.map (dP^[m]) μ=μ:=fun m=>by
         induction m with
         | zero=>simp
         | succ m ih=>rw[i4,←jX ac (ac.iterate m),ih,Y.2.2]
        rw[nQ,←fY (ac.iterate r) ((ar [a]).preimage (l (o N))),m8 r]
        change μ.real (dZ a₀ (o N)⁻¹'dG [a])=_;split_ifs with hU
        · rw[hU];have mU:dZ a₀ (o N)⁻¹'dG [a₀]=dG [a₀]∪{x:ℤ→α|x 0∉o N}:=by
           ext x;simp only[gS,cylinder,fj,OccursAt,List.length_singleton,kq,Fin.val_zero,fQ,gq,
            eC,eR,clampConfig,
            Set.mem_union]
           by_cases h:x 0∈o N<;>simp[h]
          have n4:Disjoint (dG [a₀]) {x:ℤ→α|x 0∉o N}:=
           ij.mpr fun x O R=>R (by
            have hxa:x 0=a₀:=by simpa using O ⟨0,jY⟩
            rw[hxa]
            exact gr _ (q k))
          rw[mU,measureReal_union n4 ((o N).finite_toSet.measurableSet.compl.preimage (gl 0))]
          congr 1
          have nM:μ.real {x:ℤ→α|x 0∉o N}=1-∑ c∈o N,μ.real (dG [c]):=by
           have e3:({x:ℤ→α|x 0∉o N})ᶜ=⋃ c∈o N,dG [c]:=by
            ext x;simp only[kD,fj,not_not,iN,cylinder,OccursAt,List.length_singleton,kq,
             Fin.val_zero,fQ,gq,eC,eR]
            exact⟨fun h=>⟨x 0,h,rfl⟩,fun⟨c,hc,h⟩=>h▸hc⟩
           have it:iC (↑(o N)) fun c:α=>dG [c]:=
            fun k0 _ mW _ hne=>ij.mpr fun x O R=>hne (by
             have u1:x 0=k0:=by simpa using O ⟨0,jY⟩
             have u2:x 0=mW:=by simpa using R ⟨0,jY⟩
             exact u1.symm.trans u2)
           have n2:gI {x:ℤ→α|x 0∉o N}:=(o N).finite_toSet.measurableSet.compl.preimage (gl 0)
           have:=probReal_compl_eq_one_sub (μ:=μ) n2
           rw[e3,i9 it fun c _=> ar [c]] at this;linarith only[this]
          have hg:(∑ c∈o N,μ.real (dG [c]))+ ∑' c:{c:α//c∉o N},μ.real (dG [c.1])=1:=by
           exact(E.summable.sum_add_tsum_compl (s:=o N)).trans E.tsum_eq
          linarith only[nM,hg]
        · have mU:dZ a₀ (o N)⁻¹'dG [a]=dG [a]:=by
           ext x;simp only[gS,cylinder,fj,OccursAt,List.length_singleton,kq,Fin.val_zero,fQ,gq,
            eC,eR,clampConfig]
           by_cases h:x 0∈o N
           · simp only[h,↓reduceIte]
           · simp only[h,↓reduceIte];exact⟨fun he=>absurd he.symm hU,fun he=>absurd (he▸ha) h⟩
          rw[mU]
       have gw:W.image (fun w=>w.getD r a₀)=o N:=by
        ext a;simp only[ff]
        refine⟨fun⟨w,hw,g1⟩=>?_,fun ha=>⟨dL L a,(c4 (o N) L _).mpr ⟨eL,fun b hb=>(ix hb)▸ha⟩,
         by simp[nu]⟩⟩
        rw[←g1,eD,eG (by rw[((c4 _ L w).mp hw).1];exact nu),eT]
        exact((c4 (o N) L w).mp hw).2 _ (f4 _)
       have nv:W.image (fun w=>π (w.getD r a₀))=A:=by
        have:W.image (fun w=>π (w.getD r a₀))=(W.image (fun w=>w.getD r a₀)).image π:=by
         ext b;simp only[ff]
         exact⟨fun⟨w,hw,he⟩=>⟨w.getD r a₀,⟨w,hw,rfl⟩,he⟩,fun⟨a,⟨w,hw,g1⟩,he⟩=>⟨w,hw,g1▸he⟩⟩
        rw[this,gw];ext b;simp only[ff]
        refine⟨fun⟨a,_,ny⟩=>by
         rw[←ny];dsimp only[π];split_ifs with h
         · exact h
         · exact q k,
         fun hb=>⟨b,gr _ hb,by simp[π,hb]⟩⟩
       have nX:∀ b∈A,
         ∑ w∈W with π (w.getD r a₀)=b,(I N).real (dG w)=
          if b=a₀ then μ.real (dG [a₀])+ ∑' c:{c:α//c∉A},μ.real (dG [c.1])
          else μ.real (dG [b]):=fun b hb=>by
        have nY:(∑ w∈W with π (w.getD r a₀)=b,(I N).real (dG w))=
          ∑ a∈o N with π a=b,∑ w∈W with w.getD r a₀=a,(I N).real (dG w):=by
         rw[←jc fun mV _ mX _ hne=>iy.mpr fun w O R=> hne ((eJ.mp O).2.symm.trans (eJ.mp R).2)]
         congr 1;ext w;simp only[eJ,eZ]
         refine⟨fun⟨hw,n3⟩=>⟨w.getD r a₀,⟨by rw[←gw];exact fC _ hw,
          n3⟩,hw,rfl⟩,fun⟨a,⟨_,ny⟩,hw,g1⟩=>⟨hw,g1.symm▸ny⟩⟩
        rw[nY,eS rfl fun a ha=>nC a (eJ.mp ha).1];split_ifs with hb0
        · rw[hb0];have mO:(o N).filter (fun a=>π a=a₀)=insert a₀ (o N\A):=by
           ext a;simp only[eJ,mem_insert,f1];dsimp only[π];have nj:a₀∈o N:=gr _ (q k)
           by_cases dq:a∈A
           · simp only[dq,↓reduceIte,not_true_eq_false,and_false,or_false]
             exact⟨fun h=>h.2,fun h=>⟨h▸nj,h⟩⟩
           · simp only[dq,↓reduceIte,and_true,gu];exact⟨Or.inr,fun h=>h.elim (fun e=>e▸nj) id⟩
          rw[mO,mr (fun h=>(f1.mp h).2 (q k)),fp rfl,
           eS rfl fun a ha=>eX (fun h=>(f1.mp ha).2 (h▸q k))]
          have O:(∑ a∈o N,μ.real (dG [a]))+ ∑' c:{c:α//c∉o N},μ.real (dG [c.1])=1:=by
           exact(E.summable.sum_add_tsum_compl (s:=o N)).trans E.tsum_eq
          have R:(∑ a∈A,μ.real (dG [a]))+ ∑' c:{c:α//c∉A},μ.real (dG [c.1])=1:=by
           exact(E.summable.sum_add_tsum_compl (s:=A)).trans E.tsum_eq
          have h3:∑ a∈o N,μ.real (dG [a])=(∑ a∈A,μ.real (dG [a]))+∑ a∈o N\A,μ.real (dG [a]):=by
           rw[←lN disjoint_sdiff,lH (subset_union_left:A⊆o N)]
          linarith only[O,R,h3]
        · have mO:(o N).filter (fun a=>π a=b)={b}:=by
           ext a;simp only[eJ,j7];dsimp only[π];by_cases dq:a∈A
           · simp only[dq,↓reduceIte];exact⟨fun h=>h.2,fun h=>⟨h▸gr _ hb,h⟩⟩
           · simp only[dq,↓reduceIte,Ne.symm hb0,and_false];exact⟨False.elim,fun e=>dq (e.symm▸hb)⟩
          rw[mO,jl,eX hb0]
       rw[gw,nv]
       have nL:(∑ a∈o N,dJ (∑ w∈W with w.getD r a₀=a,(I N).real (dG w)))=
         ∑ a∈o N,dJ (if a=a₀ then μ.real (dG [a₀])+ ∑' c:{c:α//c∉o N},μ.real (dG [c.1])
          else μ.real (dG [a])):=
        eS rfl fun a ha=>fD dJ (nC a ha)
       have nK:(∑ b∈A,dJ (∑ w∈W with π (w.getD r a₀)=b,(I N).real (dG w)))=
         ∑ b∈A,dJ (if b=a₀ then μ.real (dG [a₀])+ ∑' c:{c:α//c∉A},μ.real (dG [c.1])
          else μ.real (dG [b])):=
        eS rfl fun b hb=>fD dJ (nX b hb)
       rw[nL,nK];have nF:o N=insert a₀ ((A.erase a₀)∪(o N\A)):=by
        ext a;simp only[mem_insert,jZ,mem_erase,f1];by_cases hU:a=a₀
        · subst hU;have:a∈o N:=gr _ (q k);simp[this]
        · by_cases dq:a∈A
          · have:a∈o N:=gr _ dq;simp[hU,dq,this]
          · simp[hU,dq]
       have nO:A=insert a₀ (A.erase a₀):=(insert_erase (q k)).symm
       let hM:α→ℝ:=fun a=>dJ (if a=a₀ then μ.real (dG [a₀])+
        ∑' c:{c:α//c∉o N},μ.real (dG [c.1]) else μ.real (dG [a]))
       let mT:α→ℝ:=fun a=>dJ (if a=a₀ then μ.real (dG [a₀])+
        ∑' c:{c:α//c∉A},μ.real (dG [c.1]) else μ.real (dG [a]))
       have nR:∑ a∈o N,hM a=hM a₀ + (∑ a∈A.erase a₀,dJ (μ.real (dG [a])))+
         (∑ a∈o N\A,dJ (μ.real (dG [a]))):=by
        conv_lhs=>rw[nF]
        rw[mr (fun h=>(jZ.mp h).elim (fun O=>(mem_erase.mp O).1 rfl) (fun R=>(f1.mp R).2 (q k))),
         lN (iy.mpr fun a O R=> (f1.mp R).2 (mem_erase.mp O).2),li]
        congr 1;congr 1
        · exact eS rfl fun a ha=>by dsimp only[hM];rw[eX (mem_erase.mp ha).1]
        · exact eS rfl fun a ha=>by
           dsimp only[hM];rw[eX fun h:a=a₀=> (f1.mp ha).2 (h▸q k)]
       have nN:∑ a∈A,mT a=mT a₀ + ∑ a∈A.erase a₀,dJ (μ.real (dG [a])):=by
        conv_lhs=>rw[nO]
        rw[mr (notMem_erase a₀ A)];congr 1
        exact eS rfl fun a ha=>by dsimp only[mT];rw[eX (mem_erase.mp ha).1]
       change(∑ a∈o N,hM a)-(∑ a∈A,mT a)≤_;rw[nR,nN];dsimp only[hM,mT];simp only[↓reduceIte]
       have hP:∑ a∈o N\A,dJ (μ.real (dG [a]))≤ ∑' c:{c:α//c∉A},dJ (μ.real (dG [c.1])):=by
        let nP:{x:α//x∈o N\A} ↪ {c:α//c∉A}:=
         ⟨fun x=>⟨x.1,(f1.mp x.2).2⟩,fun _ _ h=>f6 (Subtype.mk.inj h)⟩
        let sub:fw {c:α//c∉A}:=(o N\A).attach.map nP
        have:∑ x∈sub,dJ (μ.real (dG [x.1]))=∑ a∈o N\A,dJ (μ.real (dG [a])):=by
         simp only[sub,sum_map];exact mq (o N\A) fun a=>dJ (μ.real (dG [a]))
        rw[←this];exact(gn.subtype _).sum_le_tsum sub fun _ _=> f3 fh gy
       dsimp only[K];linarith only[hP]
      rw[nq] at ew;refine ew.trans ((e4 nn).trans ?_)
      rw[f5,f9,fo]
     have W:Tendsto (fun N:ℕ=> ∑' c:{c:α//c∉o N},μ.real (dG [c.1])) gf (nhds 0):=by
      rw[gH];refine⟨fun z hz=>fc fun _=> eO hz (jH fun _=>fh),fun z hz=>?_⟩
      have h9:=E;rw[HasSum,SummationFilter.unconditional_filter] at h9
      obtain⟨D,hD⟩:=((gH.mp h9).1 (1-z) (by linarith)).exists;let hq:=D.sup fun d=>fH (t d)+1
      refine(eV hq).mono fun N hN=>?_
      have ew:D⊆o N:=fun d hd=>gZ _ (ff.mpr ⟨fH (t d),eN.mpr (eO (fE _)
        ((fG (f:=fun d=>fH (t d)+1) hd).trans hN)),
        fS (t d)⟩)
      have np:∑ d∈D,μ.real (dG [d])≤∑ d∈o N,μ.real (dG [d]):= eQ ew fun _ _ _=>fh
      have hg:(∑ d∈o N,μ.real (dG [d]))+
        ∑' c:{c:α//c∉o N},μ.real (dG [c.1])=1:=
       (E.summable.sum_add_tsum_compl (s:=o N)).trans E.tsum_eq
      linarith only[hD,np,hg]
     have nd:∀ S:fw {w:e7 α//w.length=L},
       (∑ w∈S,dJ (μ.real (dG w.1)))-(dW G L).toReal ≤ (L:ℝ)*K:=fun S=>by
      let hq:=S.sup fun w=>w.1.toFinset.sup fun b=>fH (t b)+1
      have m4:∀ w∈S,Tendsto (fun N:ℕ=>(I N).real (dG w.1)) gf
        (nhds (μ.real (dG w.1))):=fun w _=>by
       have ho:∀ᶠ N in gf,μ.real (dG w.1)≤(I N).real (dG w.1)∧
         (I N).real (dG w.1)≤μ.real (dG w.1)+ (L:ℝ)*∑' c:{c:α//c∉o N},μ.real (dG [c.1]):=
        (eV hq).mono fun N hN=>by
         have nZ:∀ b∈w.1,b∈o N:=fun b hb=>gZ _ (ff.mpr ⟨fH (t b),eN.mpr (eO (fE _)
           (((fG (f:=fun b=>fH (t b)+1) (kF.mpr hb)).trans
            (fG (s:=S) (f:=fun u:{w:e7 α//w.length=L}=>u.1.toFinset.sup fun b=>fH (t b)+1)
             ‹w∈S›)).trans hN)),
           fS (t b)⟩)
         have nw:dG w.1⊆dZ a₀ (o N)⁻¹'dG w.1:=
          fun x hx i=>by
           have hi:=hx i;simp only[eP,eC] at hi;have hm:x (i.1:ℤ)∈o N:=hi▸nZ _ (f4 _)
           simp only[eP,eC,clampConfig,fp hm];exact hi
         have nr:dZ a₀ (o N)⁻¹'dG w.1 ⊆
           dG w.1∪⋃ j∈dI L,{x:ℤ→α|x (j:ℤ)∉o N}:=fun x hx=>by
          by_cases h5:∀ j∈dI L,x (j:ℤ)∈o N
          · refine Or.inl fun i=>?_
            have:=hx i;have nc:w.1.length=L:=w.2;have hm:=h5 i.1 (eN.mpr (lt_of_lt_of_eq i.2 nc))
            simpa only[eP,clampConfig,hm,↓reduceIte] using this
          · simp only[not_forall] at h5;rcases h5 with⟨j,hj,nT⟩;exact Or.inr (kw hj nT)
         have nU:∀ j:ℕ,μ.real {x:ℤ→α|x (j:ℤ)∉o N}=
           ∑' c:{c:α//c∉o N},μ.real (dG [c.1]):=fun j=>by
          have m5:Measure.map (dP^[j]) μ=μ:=by
           induction j with
           | zero=>simp
           | succ r ih=>rw[i4,←jX ac (ac.iterate r),ih,Y.2.2]
          have nH:μ {x:ℤ→α|x (j:ℤ)∉o N}=μ {x:ℤ→α|x 0∉o N}:=by
           have nI:(Measure.map (dP^[j]) μ) {x:ℤ→α|x 0∉o N}=
             μ (dP^[j]⁻¹'{x:ℤ→α|x 0∉o N}):=
            fY (ac.iterate j) ((o N).finite_toSet.measurableSet.compl.preimage (gl 0))
           rw[m5] at nI;rw[nI];congr 1
           ext x;simp[aa]
          have na:μ.real {x:ℤ→α|x (j:ℤ)∉o N}=μ.real {x:ℤ→α|x 0∉o N}:=by simp only[gL,nH]
          rw[na];have e3:({x:ℤ→α|x 0∉o N})ᶜ=⋃ c∈o N,dG [c]:=by
           ext x;simp only[kD,fj,not_not,iN,cylinder,OccursAt,List.length_singleton,kq,
            Fin.val_zero,fQ,gq,eC,eR]
           exact⟨fun h=>⟨x 0,h,rfl⟩,fun⟨c,hc,h⟩=>h▸hc⟩
          have it:iC (↑(o N)) fun c:α=>dG [c]:=
           fun k0 _ mW _ hne=>ij.mpr fun x O R=>hne (by
            have u1:x 0=k0:=by simpa using O ⟨0,jY⟩
            have u2:x 0=mW:=by simpa using R ⟨0,jY⟩
            exact u1.symm.trans u2)
          have ht:μ.real ({x:ℤ→α|x 0∉o N})ᶜ =
            1-μ.real {x:ℤ→α|x 0∉o N}:=
           probReal_compl_eq_one_sub ((o N).finite_toSet.measurableSet.compl.preimage (gl 0))
          rw[e3,i9 it fun c _=> ar [c]] at ht
          have hg:(∑ c∈o N,μ.real (dG [c]))+
            ∑' c:{c:α//c∉o N},μ.real (dG [c.1])=1:=
           (E.summable.sum_add_tsum_compl (s:=o N)).trans E.tsum_eq
          linarith only[ht,hg]
         have m0:(I N).real (dG w.1)=μ.real (dZ a₀ (o N)⁻¹'dG w.1):=by
          dsimp only[I];rw[gL,gL,fY (l (o N)) (ar w.1)]
         rw[m0];refine⟨measureReal_mono nw,(measureReal_mono nr).trans ?_⟩
         refine(measureReal_union_le _ _).trans (kK f7 ?_)
         refine(measureReal_biUnion_finset_le _ _).trans ?_
         simp_rw[nU];rw[f5,f9,fo]
       exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ft
        (by simpa only[kx,gq] using ft.add (W.const_mul (L:ℝ)))
        (ho.mono fun _ h=>h.1) (ho.mono fun _ h=>h.2)
      have hK:Tendsto (fun N:ℕ=> (∑ w∈S,dJ ((I N).real (dG w.1)))- (dW G L).toReal) gf
        (nhds ((∑ w∈S,dJ (μ.real (dG w.1)))- (dW G L).toReal)):=
       (tendsto_finsetSum S fun w hw=>
        Real.continuous_negMulLog.continuousAt.tendsto.comp (m4 w hw)).sub
        ft
      have hR:Tendsto (fun N:ℕ=> (L:ℝ)*(K+(dJ (μ.real (dG [a₀])+
          ∑' c:{c:α//c∉o N},μ.real (dG [c.1]))-
         dJ (μ.real (dG [a₀]))))) gf
        (nhds ((L:ℝ)*K)):=by
       let p0:ℝ:=μ.real (dG [a₀]);have O:Tendsto (fun N:ℕ=>p0+∑' c:{c:α//c∉o N},μ.real (dG [c.1]))
        gf (nhds (p0+0)):=ft.add W;rw[gq] at O
       have R:Tendsto (fun N:ℕ=>dJ (p0+∑' c:{c:α//c∉o N},μ.real (dG [c.1]))-dJ p0)
         gf (nhds (dJ p0-dJ p0)):=
        (Real.continuous_negMulLog.continuousAt.tendsto.comp O).sub ft
       simpa only[jq,gq] using ((ft (x:=K)).add R).const_mul (L:ℝ)
      refine le_of_tendsto_of_tendsto hK hR ((eV hq).mono fun N hN=>?_)
      have h8:∑ w∈S,dJ ((I N).real (dG w.1))≤ ∑ u∈c3 (o N) L,dJ ((I N).real (dG u)):=by
       have:eY (I N):=⟨by rw[fY (l (o N)) jQ,kE,measure_univ]⟩
       rw[←ja (f:=fun u:e7 α=>dJ ((I N).real (dG u))) (g:=Subtype.val) fun _ _ _ _ h=>f6 h]
       refine eQ (fun u hu=>?_) (fun _ _ _=> f3 fh gy)
       rcases ff.mp hu with⟨w,hw,rfl⟩
       exact(c4 (o N) L w.1).mpr ⟨w.2,fun b hb=>gZ _ (ff.mpr ⟨fH (t b),eN.mpr (eO
         (fE _) (((fG (f:=fun b=>fH (t b)+1)
          (kF.mpr hb)).trans (fG (s:=S) (f:=fun u:{w:e7 α//w.length=L}=>u.1.toFinset.sup fun b=>fH
           (t b)+1) hw)).trans hN)),
         fS (t b)⟩)⟩
      linarith only[h8,hV N]
     have nk:=m3;rw[HasSum,SummationFilter.unconditional_filter] at nk
     have O:(dW μ L).toReal-(dW G L).toReal ≤
       (L:ℝ)*K:=
      le_of_tendsto (nk.sub ft) (fc nd)
     have nE:=eI hZ.le (eU L);linarith only[O,nE]
    have o:((h4-ε:ℝ):fW)≤dT XA φ:=by
     have I:=((mJ XA U).1 G bq Z);have R:=I.2;rw[←j4 I.1.ne,←my] at R
     exact(fI.mpr (by linarith only[m1,m6,ns])).trans R
    rcases da hT hmix m7 A (q k) ⟨C,hC,θ,nW,mZ⟩ with⟨I,K⟩
    exact o.trans (K.trans ((k4 (d4 (dQ T I) φ) a₀).trans (k4 (fun n=>dN (dQ T n) φ) I)))
  · rw[not_lt,le_bot_iff] at hp;rw[hp];exact ke
 have aq:(⨆ n:ℕ,dN (dQ T n) φ)=P:= fB (J.1.trans (J.2.1.trans M.2.2.1.le)) fs
 have e0:(⨆ n:ℕ,dT (dQ T n) φ)=P:= fB (J.2.1.trans M.2.2.1.le) (aq▸J.1)
 have an:dN X φ=P:= fB (J.2.2.2.2.1.trans (J.2.2.2.2.2.1.trans M.2.2.1.le)) (aq▸J.2.2.2.1)
 have hQ:eb X φ=P:= fB (J.2.2.2.2.2.1.trans M.2.2.1.le) (an▸J.2.2.2.2.1)
 have fu:(⨅ n:ℕ,dN (dM F n) φ)=P:=
  fB (J.2.2.2.2.2.2.2.1.trans M.2.1.le)
   (an▸le_iInf fun n=>aM (show X⊆dM F n from fun x hx i _=>(hF.2 x).mp hx i) φ)
 have nb:mv (fun n:ℕ=>dT (dQ T n) φ):= fun _ _ h=>aJ (a6 T h) φ
 have ng:mv (fun n:ℕ=>dN (dQ T n) φ):= fun _ _ h=>aM (a6 T h) φ
 have m9:Antitone (fun n:ℕ=>dN (dM F n) φ):= fun _ _ h=>aM (a5 F h) φ
 exact⟨e0▸iY nb,aq▸iY ng,fu▸jS m9,M.1,e0.trans fu.symm,an,hQ,M.2.2.1,M.2.2.2.1,M.2.2.2.2⟩
/-- Automatic strong one-symbol summability and eight-way pressure coincidence on `renewalShift`
for potentials with uniform first-cylinder Hölder variation (`IsLocallyHolder φ`, including `k = 0`)
and finite scaled upper Gurevich pressure `gurevichPressure (upperShift F n₀) (t • φ) < ⊤` at some
`t ∈ (0, 1)`: this explains why any finite-pressure counterexample on `renewalShift` must either
relax uniform first-cylinder variation (as `diagPotential` does) or violate finite-entropy
summability, while keeping uniform first-cylinder variation forces moving to a non-hereditary shift
(as `cascadeShift` does). -/
theorem renewalShift_var1_finite_coincidence {F : ℕ → List ℕ} {T : ℕ → List ℕ × ℕ} {N : ℕ → ℕ}
    (hF : IsForbiddenPresentation renewalShift F)
    (hT : IsTransitionPresentation renewalShift T N)
    (hmix : IsStronglyTransitionMixing renewalShift T)
    {φ : (ℤ → ℕ) → ℝ} (hH : IsLocallyHolder φ)
    (hfin : ∃ n₀ : ℕ, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      gurevichPressure (upperShift F n₀) (fun x => t * φ x) < ⊤) :
    IsStronglyOneSummable φ ∧
      (⨆ n : ℕ, topPressure (lowerShift T n) φ) = (⨅ n : ℕ, gurevichPressure (upperShift F n) φ) ∧
      (⨆ n : ℕ, topPressure (lowerShift T n) φ) = variationalPressure renewalShift φ ∧
      variationalPressure renewalShift φ < ⊤ := by
 have e:ev φ:=by
  rcases hfin with⟨n₀,t,⟨J,R⟩,A⟩;rcases hH with⟨C,hC,θ,_,O⟩
  have o:∀ x y:ℤ→ℕ,x 0=y 0→|φ x-φ y|≤C:=fun x y B=>by
   simpa only[kf,gv] using O x y B 0 fun j b=>by
    simp only[fQ,abs_nonpos_iff] at b;subst b;exact B
  have I:d4 (dM F n₀) (fun x=>t*φ x) 0<⊤:= gE (k4 (d4 (dM F n₀) _) 0) A;have c:¬(∃ᶠ L in gf,dR (dM
   F n₀) (fun x=>t*φ x) 0 L=⊤):= fun b=>I.ne (aH b);rw[Filter.not_frequently] at c
  obtain⟨L,W,v⟩:∃ L≥2,
    dR (dM F n₀) (fun x=>t*φ x) 0 L≠⊤:=
   (c.and (eV 2)).exists.imp fun L ⟨b,d⟩=>⟨d,b⟩
  let M:ℕ:=(dI n₀).sup fun i=>bk (F i);let q:ℕ→(ℤ→ℕ):=fun a=> a9 (dL (L-1) 0++[a])
  let s:ℕ→ℝ:=fun a=> if M<a then φ (dP^[L-1] (q a))+C else φ (fun _=>a)+C
  have b:∀ a r,r<L→q a (r:ℤ)=if r=L-1 then a else 0:=fun a r S=>by
   dsimp only[q,a9];have l:(dL (L-1) 0++[a]).length=L:=by simp;omega
   have g:((r:ℤ) % ((dL (L-1) 0++[a]).length:ℤ)).toNat=r:=(by rw[l,fT (by omega) (by omega),gc])
   have d:(dL (L-1) 0++[a]).length≠0:=by rw[l];omega
   rw[dif_neg d];simp only[g,eC];split_ifs with Q
   · subst Q;rw[eH (by simp)];simp
   · rw[eF (by simp;omega),e6]
  have D:∀ x:ℤ→ℕ,φ x≤s (x 0):=fun x=>by
   dsimp only[s];split_ifs with h
   · have B:x 0=(dP^[L-1] (q (x 0))) 0:=(by simp only[aa,eP,b (x 0) (L-1) (by omega),↓reduceIte])
     linarith only[(l4.mp (o x _ B)).2]
   · linarith only[(l4.mp (o x (fun _=>x 0) rfl)).2]
  refine⟨s,t,⟨J,R⟩,D,?_⟩
  rw[←fU (M+1)]
  let u:ℕ→{x:ℤ→ℕ//x∈dM F n₀∧dP^[L] x=x∧x 0=0}:=fun j=>
   let a:=j+(M+1);have l:(dL (L-1) 0++[a]).length=L:=by simp;omega
   ⟨q a,fun i V ⟨p,G⟩=>by
    by_cases m:∀ d:Fin (F i).length,(F i).get d=0
    · exact(hF.2 (fun _=>0)).mp br i ⟨0,fun d=>(m d).symm⟩
    · simp only[not_forall] at m;rcases m with⟨d,P⟩;have g:=G d
      have E:dP^[L] (q a)=q a:=l▸ba _ (by omega);rw[bb E (by omega:0<L)] at g
      let r:=((p+(d.1:ℤ)) % (L:ℤ)).toNat;have K:r<L:=by
       have:=fV (p+(d.1:ℤ)) (by omega:(0:ℤ)<L)
       have:=fi (p+(d.1:ℤ)) (by omega:(L:ℤ)≠0);omega
      rw[show(p+(d.1:ℤ)) % (L:ℤ)=(r:ℤ) from (gj (fi _ (by omega))).symm,b a r K] at g
      split_ifs at g with Q
      · have U:a≤M:=(bl (g▸j0 (F i) d)).trans (fG (f:=fun i=>bk (F i)) (eN.mpr V));omega
      · exact P g.symm,
    l▸ba _ (by omega),
    by
     simpa only[fQ,show(0:ℕ)≠L-1 by omega,↓reduceIte]
     using b a 0 (by omega)⟩
  have m:gJ u:=fun P U Q=>by
   have d:=jC (fD Subtype.val Q) (((L-1:ℕ):ℤ))
   simp only[u,b _ (L-1) (by omega),↓reduceIte] at d;omega
  have d:(∑' j:ℕ,ofReal (exp (dH (fun x=>t*φ x) L (u j).1)))≠⊤:=
   fR v (fe m (fun z=>ofReal (exp (dH (fun x=>t*φ x) L z.1))))
  have g:Summable (fun j:ℕ=> exp (dH (fun x=>t*φ x) L (u j).1)):=by
   simpa only[fk (eE _).le] using lh d
  let l:ℝ:=t*C-((L-1:ℕ):ℝ)*(t*(φ (fun _=>0)-C))
  refine iP (fun _=>(eE _).le) (fun j=>?_) (g.mul_left (exp l))
  rw[←fN];refine f8.mpr ?_
  have G:s (j+(M+1))=φ (dP^[L-1] (q (j+(M+1))))+C:= fp (by omega);rw[G]
  have E:((L-1:ℕ):ℝ)*(t*(φ (fun _=>0)-C))+ t*φ (dP^[L-1] (q (j+(M+1))))≤
    dH (fun x=>t*φ x) L (u j).1:=by
   change _≤∑ k∈dI L,t*φ (dP^[k] (q (j+(M+1))));rw[show L=(L-1)+1 by omega,gF];refine kK ?_ f7
   calc
     ((L-1:ℕ):ℝ)*(t*(φ (fun _=>0)-C))
     =∑ _∈dI (L-1),t*(φ (fun _=>0)-C):=by
      rw[f5,f9,fo]
    _ ≤ ∑ r∈dI (L-1),t*φ (dP^[r] (q (j+(M+1)))):=
      e4 fun r S=>eI (by
       have K:=eN.mp S
       have B:(dP^[r] (q (j+(M+1)))) 0=0:=(by rw[aa,eP,b _ r (by omega),eX (by omega)])
       linarith only[(l4.mp (o _ (fun _=>0) B)).1]) J.le
  dsimp only[l];linarith only[E]
 have w:=hereditary_seven_way_coincidence ⟨fun _=>0,br⟩ hF hT hmix mK.2.2.2.2.1 hH e
 exact⟨e,w.2.2.2.2.1,(tendsto_nhds_unique (iY fun _ _ h=> aJ (a6 T h) φ) w.1),w.2.2.2.2.2.2.2.2.1⟩
private def db : e5 → ℕ
  | .zero => 0
  | .one => 1
  | .level r => r + 2
private lemma dc (s : e5) : ee (db s) = s := by cases s<;>rfl
private lemma dd (b : ℕ) :
    ∀ L code : ℕ, (d8 b L code).length = L
  | 0, _ => rfl
  | L + 1, code => by simp only [decodeCascadeWord, eW, dd]
private lemma de {m : ℕ} : ∀ (L code r : ℕ), m + 1 ≤ r → CascadeSym.level r ∉ d8 (m + 3) L code
 | 0, _, _, _, h => by simp [decodeCascadeWord] at h
 | L + 1, code, r, hr, h => by
    rcases j5.mp h with hhd | htl
    · have : code % (m + 3) < m + 3 := mC code (by omega)
      match hm : code % (m + 3) with
      | 0 => rw [hm] at hhd; cases hhd
      | 1 => rw [hm] at hhd; cases hhd
      | k + 2 => rw [hm] at hhd; cases hhd; omega
    · exact de L (code / (m + 3)) r hr htl
private lemma df {b : ℕ} (a : 0 < b) : ∀ w : e7 e5, (∀ s ∈ w, db s < b) →
 ∃ code : ℕ, d8 b w.length code = w
 | [], _ => ⟨0, rfl⟩
 | s :: tl, hall => by
    rcases df a tl (fun t ht => hall t (List.mem_cons_of_mem s ht)) with ⟨c, hc⟩
    have hs : db s < b := hall s mj
    refine ⟨db s + c * b, ?_⟩
    simp only [eW, decodeCascadeWord, jR,
      kL hs, dc,
      Nat.add_mul_div_right _ _ a, Nat.div_eq_zero_iff.mpr (Or.inr hs), eP, hc]
private abbrev dg : e5 → Bool
  | .zero => true
  | _ => false
private abbrev dh (x : ℤ → e5) (j : ℤ) (m : ℕ) : e7 e5 :=
  (List.range (3 ^ (m + 2))).map fun k => x (j - ((3 ^ (m + 2) - k : ℕ) : ℤ))
private lemma di (x : ℤ → e5) (j : ℤ) (m : ℕ) : (dh x j m).length = 3 ^ (m + 2) := by simp[dh]
private lemma dj (x : ℤ → e5) (j : ℤ) (m k : ℕ) (a : k < 3 ^ (m + 2)) :
 (dh x j m)[k]'(by simp [dh, a]) = x (j - ((3 ^ (m + 2) - k : ℕ) : ℤ)) := by simp[dh]
private def dk : e5 → ℕ
  | .level r => r + 1
  | _ => 0
private def dl (w : e7 e5) : ℕ := (w.map dk).foldr max 0
private lemma dm {r : ℕ} {w : e7 e5} (h : CascadeSym.level r ∈ w) : r < dl w := by
 induction w with
 | nil=>cases h
 | cons a tl ih=>
  simp only[dl,iv,List.foldr_cons];rcases j5.mp h with rfl|b
  · exact kr (fE r) (fm _ _)
  · exact kr (ih b) (fg _ _)
private lemma dn : ei d0 d5 := by
 refine⟨fun i=>by
  dsimp only[d5,cascadeForbidden];split_ifs <;>
   exact jO _ (jM _ _),
  fun x=>⟨fun G i ⟨b,a⟩=>?_,fun D j m e=>?_⟩⟩
 · dsimp only[d5,cascadeForbidden] at a
   by_cases g:Nat.ble (3^(i.unpair.1+1))
     ((d8 (i.unpair.1+3) (3^(i.unpair.1+2)) i.unpair.2).countP dg)=true
   · change dX (if Nat.ble (3^(i.unpair.1+1))
       ((d8 (i.unpair.1+3) (3^(i.unpair.1+2)) i.unpair.2).countP dg)=true then _ else _) x b at a
     rw[fp g] at a;have e:x (b+9)=.level 0:=(by simpa using a ⟨9,by simp⟩)
     have c:dh x (b+9) 0=dL 9 .one:=
      fa (by simp[dh]) fun k v t=>by
       rw[dj _ _ _ k (by simpa[dh] using v),e6];have d:k<9:=by simpa using t
       have p:=a ⟨k,by simp;omega⟩
       have f:(dL 9 kI++[CascadeSym.level 0])[k]'(by simp;omega)=kI:=(by rw[eF (by simp[d]),e6])
       rw[eC,f] at p;dsimp only[kI] at p;rw[←p];congr 1;push_cast;omega
     have f:=(G (b+9) 0 e).2;unfold dh at c;rw[c] at f;rcases f with⟨r,_,u⟩|l
     · cases ix u
     · dsimp only[dL] at l;simp at l
   · change dX (if Nat.ble (3^(i.unpair.1+1))
       ((d8 (i.unpair.1+3) (3^(i.unpair.1+2)) i.unpair.2).countP dg)=true then _ else _) x b at a
     rw[eX g] at a;let m:=i.unpair.1;let w:=d8 (m+3) (3^(m+2)) i.unpair.2
     have d:w.length=3^(m+2):=dd _ _ _;have e:x (b+((3^(m+2):ℕ):ℤ))=.level m:=by
      have p:=a ⟨3^(m+2),by
       rw[eK,d,e8];exact fE _⟩
      rw[eC,eH (d.le)] at p;simpa only[d,fO,ip] using p
     have c:dh x (b+((3^(m+2):ℕ):ℤ)) m=w:=
      fa (by simp[dh,d]) fun k v t=>by
       rw[dj _ _ _ k (by rwa[d] at t)];have q:k<w.length:=by rwa[di] at v
       have p:=a ⟨k,by
        rw[eK,e8];exact Nat.lt_succ_of_lt q⟩
       rw[eC,eF q] at p;have C:k<3^(m+2):=by rwa[d] at q
       rw[←p];congr 1;push_cast[C.le];omega
     have f:=(G _ m e).2;unfold dh at c;rw[c] at f;rcases f with⟨r,p,u⟩|l
     · exact de _ _ r p u
     · exact g (lL.mpr l)
 · refine⟨di x j m,?_⟩
   by_contra o
   have F:∀ r,m+1 ≤ r→CascadeSym.level r∉dh x j m:= fun r p a=>o (Or.inl ⟨r,p,a⟩)
   have I:(dh x j m).countP dg<3^(m+1):= Nat.lt_of_not_ge fun h=>o (Or.inr h)
   have A:∀ s∈dh x j m,db s<m+3:=fun s J=>by
    cases s with
    | zero=>simp[db]
    | one=>simp[db]
    | level r=>simp only[db];by_contra hge;exact F r (by omega) J
   rcases df (by omega:0<m+3) (dh x j m) A with⟨code,H⟩;rw[di] at H;let i:=jA m code
   have B:d5 i=dh x j m++[.level m]:=by
    dsimp only[d5,cascadeForbidden];simp only[i,l0,H];change(if Nat.ble (3^(m+1)) ((dh x j
     m).countP dg)=true then _ else _)=_;rw[eX (by rw[lL];omega)]
   refine D i ⟨j-((3^(m+2):ℕ):ℤ),fun n=>?_⟩
   simp only[eC,B];by_cases y:n.1<3^(m+2)
   · rw[eF (by rw[di];exact y),dj x j m n.1 y];congr 1;omega
   · have E:n.1=3^(m+2):=(by have:=n.2;simp[B] at this;omega)
     have z:(dh x j m).length=3^(m+2):=di x j m;simp only[E,mm,e];rw[eH z.le];simp[z]
private lemma dp {m : ℕ} {w : e7 e5} (g : ey m w) : ∃ i : ℕ, d3 i = (w, .level m) := by
 let b:ℕ:=(w.map db).foldr max 0
 have d:∀ s∈w,db s<b+1:=fun s p=>by
  suffices ∀ l:e7 e5,s∈l →
    db s≤(l.map db).foldr max 0
   from i7 (this w p)
  intro l;induction l with
  | nil=>intro h;cases h
  | cons a tl ih=>
   intro h;rcases j5.mp h with rfl|e
   · exact fm _ _
   · exact(ih e).trans (fg _ _)
 rcases df (iS b) w d with⟨code,j⟩;rw[g.1] at j;let i:=3*jA m (jA b code)+2;refine⟨i,?_⟩
 dsimp only[d3,cascadeTransition];have k:i % 3=2:=by omega
 have n:i/3=jA m (jA b code):=by omega
 have c:((w.any fun s=>match s with|.level r=>Nat.ble (m+1) r|_=>false) ||
   Nat.ble (3^(m+1)) (w.countP dg))=true:=by
  rw[Bool.or_eq_true];rcases g.2 with⟨r,o,f⟩|e
  · left;rw[List.any_eq_true];exact⟨.level r,f,lL.mpr o⟩
  · right;exact lL.mpr e
 simp only[k,show(2:ℕ)≠0 by omega,show(2:ℕ)≠1 by omega,↓reduceIte,n,l0,j];exact fp c
private lemma dr : ea d0 d3 ep := by
 refine⟨fun i=>?_,fun x=>⟨fun A j=>?_,fun u j m d=>?_⟩⟩
 · dsimp only[d3,cascadeTransition];by_cases t:i % 3=0
   · simp[t,cascadeMemory]
   · by_cases e:i % 3=1
     · simp[e,cascadeMemory]
     · simp only[t,e,↓reduceIte];split_ifs
       · refine⟨fd (by rw[dd];positivity),?_⟩
         simp[dd,cascadeMemory]
       · simp[cascadeMemory]
 · match d:x j with
   | .zero=>
    have a:d3 (3*db (x (j-1)))=([x (j-1)],.zero):=by
     dsimp only[d3,cascadeTransition];simp[Nat.mul_div_right _ (by omega:0<3),dc]
    refine⟨3*db (x (j-1)),by simp[a],fun k=>?_,by simp[a,d]⟩
    have c:k.1=0:=by
     have h:k.1<(d3 _).1.length:=k.2;have g:=fD (fun p=>p.1.length) a;simp at g;omega
    simp only[eC,a,c,e8,fQ,gq,iR,eR]
   | .one=>
    have a:d3 (3*db (x (j-1))+1)=([x (j-1)],.one):=by
     dsimp only[d3,cascadeTransition]
     simp[show(3*db (x (j-1))+1) % 3=1 by omega,show(3*db (x (j-1))+1)/3=db (x (j-1)) by omega,dc]
    refine⟨3*db (x (j-1))+1,by simp[a],fun k=>?_,by simp[a,d]⟩
    have c:k.1=0:=by
     have h:k.1<(d3 _).1.length:=k.2;have g:=fD (fun p=>p.1.length) a;simp at g;omega
    simp only[eC,a,c,e8,fQ,gq,iR,eR]
   | .level m=>
    rcases dp (A j m d) with⟨i,v⟩;refine⟨i,?_,fun k=>?_,by simp[v,d]⟩
    · have c:(d3 i).1.length=3^(m+2):=(by rw[fD Prod.fst v];exact di x j m)
      exact fd (by rw[c];positivity)
    · have g:(d3 i).1=dh x j m:=fD Prod.fst v
      have c:(d3 i).1.length=3^(m+2):=(by rw[g];exact di x j m);have o:k.1<3^(m+2):=c▸k.2
      simp only[eC,c]
      have q:(d3 i).1[k.1]'k.2=(dh x j m)[k.1]'(by
        rw[di];exact o):=by simp[g]
      rw[q,dj x j m k.1 o];congr 1;omega
 · rcases u j with⟨i,_,b,a⟩;rw[d] at a;dsimp only[d3,cascadeTransition] at a b;by_cases t:i % 3=0
   · simp[t] at a
   · by_cases e:i % 3=1
     · simp[e] at a
     · simp only[t,e,↓reduceIte] at a b;split_ifs at a b with hc
       · dsimp only at a;injection a with hm;subst hm;let n:=(i/3).unpair.1
         let w:=d8 ((i/3).unpair.2.unpair.1+1) (3^(n+2)) (i/3).unpair.2.unpair.2
         have l:w.length=3^(n+2):=dd _ _ _
         have f:dh x j n=w:=fa (by simp[dh,l])
          fun k _ c=>by
           have o:k<3^(n+2):=by rwa[l] at c
           rw[dj x j n k o];have e:=b ⟨k,c⟩;simp only[eC] at e
           rw[←e];congr 1;rw[l,Nat.cast_sub o.le];omega
         refine⟨di x j n,?_⟩
         dsimp only[w,d8] at f;rw[←f,Bool.or_eq_true] at hc;rcases hc with y|z
         · rw[List.any_eq_true] at y;rcases y with⟨s,g,c⟩;cases s with
           | zero=>cases c
           | one=>cases c
           | level r=>exact Or.inl ⟨r,lL.mp c,g⟩
         · exact Or.inr (lL.mp z)
private def ds (x : ℤ → e5) (a g M : ℕ) (v : e7 e5) (j : ℤ) : e5 :=
  if j < (a : ℤ) then x j
  else if j < ((a + g : ℕ) : ℤ) then .zero
  else if j = ((a + g : ℕ) : ℤ) then .level M
  else if j < ((a + g + 1 + v.length : ℕ) : ℤ) then
    v.getD (j - ((a + g + 1 : ℕ) : ℤ)).toNat .one
  else .one
private lemma dt (x y : ℤ → e5) (a g M : ℕ) (v : e7 e5)
 (P : dl v ≤ M) (hg : 3 ^ (M + 2) ≤ g) (E : dX v y 0) : (x ∈ d0 → y ∈ d0 → ds x a g M v ∈ d0) ∧
 (∀ n : ℕ, (∀ i < n, i.unpair.1 < M) → x ∈ dM d5 n → y ∈ dM d5 n → ds x a g M v ∈ dM d5 n) := by
 let z:=ds x a g M v
 have T:x∈d0→y∈d0→z∈d0:=fun W Q j m b=>by
  by_cases N:j<(a:ℤ)
  · have e:dh z j m=dh x j m:=
     fa (by simp[dh]) fun k A _=>by
      have o:k<3^(m+2):=by simpa[dh] using A
      rw[dj z j m k o,dj x j m k o];dsimp only[z,ds];rw[fp (by omega)]
    have q:x j=.level m:=(by dsimp only[z,ds] at b;rwa[fp N] at b)
    have p:=W j m q;change ey m (dh x j m) at p;rwa[←e] at p
  · dsimp only[z,ds] at b;rw[eX N] at b;by_cases B:j<((a+g:ℕ):ℤ)
    · rw[fp B] at b;cases b
    · rw[eX B] at b;by_cases J:j=((a+g:ℕ):ℤ)
      · rw[fp J] at b;injection b with hm;subst hm
        have p:dh z j M=dL (3^(M+2)) .zero:=
         fa (by simp[dh]) fun k _ F=>by
          have o:k<3^(M+2):=by simpa using F
          rw[dj z j M k o,e6];dsimp only[z,ds];rw[eX (by omega),fp (by omega)]
        refine⟨di z j M,Or.inr ?_⟩
        change 3^(M+1)≤(dh z j M).countP dg;rw[p,lG];simp only[dg,↓reduceIte]
        exact g5 (by omega) (by omega)
      · rw[eX J] at b;by_cases L:j<((a+g+1+v.length:ℕ):ℤ)
        · rw[fp L] at b;let t:ℕ:=(j-((a+g+1:ℕ):ℤ)).toNat;have p:t<v.length:=by omega
          have I:v[t]=.level m:=(by rwa[eD,eG p,eT] at b)
          have X:m<M:= kr (dm (I▸f4 p)) P;by_cases R:t<3^(m+2)
          · refine⟨di z j m,Or.inl ⟨M,by omega,?_⟩⟩
            let k:ℕ:=3^(m+2)-(t+1);have o:k<3^(m+2):=by omega
            have H:(dh z j m)[k]'(by rw[di];exact o)=.level M:=by
             rw[dj z j m k o,show j-((3^(m+2)-k:ℕ):ℤ)=((a+g:ℕ):ℤ) by omega];dsimp only[z,ds]
             rw[eX (by omega),eX (by omega),fp rfl]
            exact H▸f4 _
          · have e:dh z j m=dh y (t:ℤ) m:=
             fa (by simp[dh]) fun k A _=>by
              have o:k<3^(m+2):=by simpa[dh] using A
              rw[dj z j m k o,dj y (t:ℤ) m k o];let s:=t-(3^(m+2)-k);have q:s<v.length:=by omega
              have u:=E ⟨s,q⟩;simp only[eP,eC] at u
              rw[show(t:ℤ)-((3^(m+2)-k:ℕ):ℤ)=(s:ℤ) by omega,u,
               show j-((3^(m+2)-k:ℕ):ℤ)=((a+g+1+s:ℕ):ℤ) by omega]
              dsimp only[z,ds]
              rw[eX (by omega),eX (by omega),eX (by omega),fp (by omega),eD,
               show(((a+g+1+s:ℕ):ℤ)-((a+g+1:ℕ):ℤ)).toNat=s by omega,eG q,eT]
            have K:y (t:ℤ)=.level m:=(by have:=E ⟨t,p⟩;simpa only[eP,eC,I] using this)
            have C:=Q (t:ℤ) m K;change ey m (dh y (t:ℤ) m) at C;rwa[←e] at C
        · rw[eX L] at b;cases b
 refine⟨T,fun n hn W Q i V ⟨h,c⟩=>?_⟩
 have f:∃ m<M,(d5 i).length=3^(m+2)+1 ∧ (∀ w,ey m w→w++[.level m]≠d5 i)∧
   z (h+((3^(m+2):ℕ):ℤ))=.level m:=by
  have U:i.unpair.1<M:=hn i V
  let C:Bool:=Nat.ble (3^(i.unpair.1+1))
   ((d8 (i.unpair.1+3) (3^(i.unpair.1+2)) i.unpair.2).countP dg)
  have K:d5 i=if C=true then
    dL 9 kI++[CascadeSym.level 0]
   else d8 (i.unpair.1+3) (3^(i.unpair.1+2)) i.unpair.2 ++ [CascadeSym.level i.unpair.1]:=rfl
  by_cases S:C=true
  · rw[K,fp S] at c ⊢;refine⟨0,by omega,by simp,fun w E O=>?_,by simpa using c ⟨9,by simp⟩⟩
    have I:w=dL 9 .one:=ia O rfl;rcases E.2 with⟨r,_,p⟩|e
    · rw[I] at p;cases ix p
    · rw[I] at e;dsimp only[dL] at e;simp at e
  · rw[K,eX S] at c ⊢;let Y:=d8 (i.unpair.1+3) (3^(i.unpair.1+2)) i.unpair.2
    have o:Y.length=3^(i.unpair.1+2):=dd _ _ _;refine⟨i.unpair.1,U,by simp[Y,o],fun w E O=>?_,?_⟩
    · have I:w=Y:=ia O rfl;rcases E.2 with⟨r,Z,p⟩|e
      · rw[I] at p;exact de _ _ r Z p
      · rw[I] at e;exact S (lL.mpr e)
    · have B:=c ⟨3^(i.unpair.1+2),by
       rw[eK,dd,e8];omega⟩
      rw[eC,eH (o.le)] at B;simpa only[o,fO,ip] using B
 rcases f with⟨m,X,G,l,b⟩;let j:=h+((3^(m+2):ℕ):ℤ);have D:dh z j m++[.level m]=d5 i:=by
  refine fa (by simp[G]) fun k A F=>?_
  have:=c ⟨k,F⟩
  simp only[eC] at this;by_cases e:k<3^(m+2)
  · rw[eF (by rw[di];exact e),dj z j m k e,←this];congr 1;omega
  · have p:k=3^(m+2):=by omega
    have o:(dh z j m).length=3^(m+2):=di z j m;subst p;rw[eH o.le];simp only[o,fO,ip];rw[←this,←b]
 by_cases N:j<(a:ℤ)
 · apply W i V;refine⟨h,fun d=>?_⟩
   rw[←c d];dsimp only[z,ds];rw[fp (by have:=d.2;omega)]
 · dsimp only[z,ds] at b;rw[eX N] at b;by_cases B:j<((a+g:ℕ):ℤ)
   · rw[fp B] at b;cases b
   · rw[eX B] at b;by_cases J:j=((a+g:ℕ):ℤ)
     · rw[fp J] at b;injection b with hm;omega
     · rw[eX J] at b;by_cases L:j<((a+g+1+v.length:ℕ):ℤ)
       · rw[fp L] at b;let t:ℕ:=(j-((a+g+1:ℕ):ℤ)).toNat;by_cases R:t<3^(m+2)
         · refine l (dh z j m) ⟨di z j m,Or.inl ⟨M,by omega,?_⟩⟩ D
           let k:ℕ:=3^(m+2)-(t+1);have H:(dh z j m)[k]'(by simp[dh];omega)=.level M:=by
            rw[dj z j m k (by omega),show j-((3^(m+2)-k:ℕ):ℤ)=((a+g:ℕ):ℤ) by omega];dsimp only[z,ds]
            rw[eX (by omega),eX (by omega),fp rfl]
           exact H▸f4 _
         · apply Q i V;refine⟨(t:ℤ)-((3^(m+2):ℕ):ℤ),fun d=>?_⟩
           have e:d.1≤3^(m+2):=by have:=d.2;omega
           let s:ℕ:=t-(3^(m+2)-d.1);have q:s<v.length:=by omega
           have u:=E ⟨s,q⟩;simp only[eP,eC] at u
           rw[←c d,show(t:ℤ)-((3^(m+2):ℕ):ℤ)+(d.1:ℤ)=(s:ℤ) by omega,
            u,show h+(d.1:ℤ)=((a+g+1+s:ℕ):ℤ) by omega]
           dsimp only[z,ds];rw[eX (by omega),eX (by omega),eX (by omega),fp (by omega)]
           simp[eG q]
       · rw[eX L] at b;cases b
/-- Structural and mixing verification for the non-Markov 3-adic cascade subshift `cascadeShift`:
it is a topologically mixing subshift presented by `cascadeForbidden` (property (1)) and
`(cascadeTransition, cascadeMemory)` (property (2)), obeys strong history-free transition mixing
(property (3)), has no uniformly bounded-memory presentation, and has topologically mixing upper
approximations `upperShift cascadeForbidden n` for every `n : ℕ`. -/
theorem cascadeShift_presentations_and_mixing [TopologicalSpace CascadeSym]
    [DiscreteTopology CascadeSym] :
    IsSubshift cascadeShift ∧
      IsForbiddenPresentation cascadeShift cascadeForbidden ∧
      IsTransitionPresentation cascadeShift cascadeTransition cascadeMemory ∧
      IsStronglyTransitionMixing cascadeShift cascadeTransition ∧
      ¬ HasBoundedMemory cascadeShift ∧
      IsTopologicallyMixing cascadeShift ∧
      (∀ n : ℕ, IsTopologicallyMixing (upperShift cascadeForbidden n)) := by
 have G:(fun _:ℤ=>kI)∈d0:=fun _ _ h=>by cases h
 have Z:=dn;have Y:=dr;have R:=mH Z Y;have o:IsSubshift d0:=⟨R.1,⟨_,G⟩,R.2.1⟩;have s:ez d0 d3:=by
  intro a b ha hb ⟨xa,hxa,hocca⟩ ⟨xb,L,hoccb⟩;let M:ℕ:=dl b;let g:ℕ:=3^(M+2)
  let u:e7 e5:=dL g .zero++[.level M];let z:=ds xa a.length g M b
  have X:z∈d0:=(dt xa xb a.length g M b f7 f7 hoccb).1 hxa L
  have c:dX (a++u++b) z 0:=fun e=>by
   simp only[eP,eC,z,ds];by_cases w:e.1<a.length
   · rw[fp (by omega),eF (by simp;omega),eF w];simpa only[eP,eC] using hocca ⟨e.1,w⟩
   · rw[eX (by omega)];by_cases O:e.1<a.length+g
     · rw[fp (by omega),eF (by simp[u];omega),eH (by omega),eF (by simp;omega),e6]
     · rw[eX (by omega)];by_cases P:e.1=a.length+g
       · simp[P,u]
       · have C:e.1<a.length+g+1+b.length:=(by have:=e.2;simp[u] at this;omega)
         have q:a.length+g<e.1:=by omega
         rw[eX (by omega),fp (by omega),eH (by simp[u];omega)]
         have o:e.1-(a++u).length=e.1-(a.length+g+1):=(by simp[u];omega)
         have d:e.1-(a.length+g+1)<b.length:=by omega
         have l:((e.1:ℤ)-((a.length+g+1:ℕ):ℤ)).toNat =e.1-(a.length+g+1):=by omega
         rw[l,eD,eG d,eT];congr 1;exact o.symm
  refine⟨u,⟨z,X,c⟩,fun p V=>?_⟩
  have Q:1≤a.length:=l5.mpr ha;have J:1≤p.1:=by omega
  have q:((a++u++b).take p.1).drop (p.1-1)=[z ((p.1:ℤ)-1)]:=by
   have E:p.1-1<(a++u++b).length:=by omega
   have D:=c ⟨p.1-1,E⟩
   simp only[eP,eC,show((p.1-1:ℕ):ℤ)=(p.1:ℤ)-1 by omega] at D;have F:p.1≤(a++u++b).length:=p.2.le
   refine fa (by rw[jL,gk,lj F];simp;omega) fun k C I=>?_
   have d:k=0:=by simp only[e8] at I;omega
   subst d;simp[D]
  have l:(a++u++b).get p=z (p.1:ℤ):=by simpa only[eP] using(c p).symm
  match hzp:z (p.1:ℤ) with
  | .zero=>
   let i:=3*db (z ((p.1:ℤ)-1))
   have d:d3 i=([z ((p.1:ℤ)-1)],.zero):=(by simp[cascadeTransition,i,dc])
   exact⟨i,by simp[d],by simp[d,J],by rw[d];exact q,by rw[l,hzp,d]⟩
  | .one=>
   let i:=3*db (z ((p.1:ℤ)-1))+1;have d:d3 i=([z ((p.1:ℤ)-1)],.one):=by
    simp[cascadeTransition,i,show i % 3=1 by omega,show i/3=db (z ((p.1:ℤ)-1)) by omega,dc]
   exact⟨i,by simp[d],by simp[d,J],by rw[d];exact q,by rw[l,hzp,d]⟩
  | .level m=>
   have W:3^(m+2)≤p.1:=by
    dsimp only[z,ds] at hzp;rw[eX (by omega)] at hzp;by_cases w:(p.1:ℤ)<((a.length+g:ℕ):ℤ)
    · rw[fp w] at hzp;cases hzp
    · rw[eX w] at hzp;by_cases O:(p.1:ℤ)=((a.length+g:ℕ):ℤ)
      · rw[fp O] at hzp;injection hzp with hm';subst hm';dsimp only[g] at O;omega
      · rw[eX O] at hzp;by_cases P:(p.1:ℤ)<((a.length+g+1+b.length:ℕ):ℤ)
        · rw[fp P] at hzp;let t:=((p.1:ℤ)-((a.length+g+1:ℕ):ℤ)).toNat;have H:t<b.length:=by omega
          have U:b[t]=.level m:=(by change b.getD t .one=.level m at hzp;rwa[eD,eG H,eT] at hzp)
          have hmM:m<M:=dm (U▸f4 H);have S:3^(m+2)≤g:=g5 (by omega) (by omega);omega
        · rw[eX P] at hzp;cases hzp
   rcases dp (X (p.1:ℤ) m hzp) with⟨i,d⟩
   refine⟨i,by rw[d];exact fd (by rw[di];positivity),by rw[d,di];exact W,?_,by rw[l,hzp,d]⟩
   rw[d];dsimp only;have F:p.1≤(a++u++b).length:=p.2.le
   have P:(dh z (p.1:ℤ) m).length=3^(m+2):=di _ _ _
   refine fa (by rw[jL,gk,lj F,P];omega) fun k C I=>?_
   have H:k<3^(m+2):=by rwa[di] at I
   rw[g4,gh,dj _ _ _ k H];have D:=c ⟨p.1-3^(m+2)+k,by omega⟩;simp only[eP,eC] at D
   have I:p.1-(dh z (p.1:ℤ) m).length+k=p.1-3^(m+2)+k:=(by rw[P]);simp only[I];rw[←D];congr 1;omega
 have K:¬ HasBoundedMemory d0:=by
  rintro⟨T,N,M,q,Q⟩
  let m:ℕ:=M;have S:M<3^(m+2):=by
   have:m<3^m:=l3 (by omega)
   have:3^m≤3^(m+2):=g5 (by omega) (by omega)
   omega
  let c:ℤ→e5:=fun j=> if j=0 then .level m else if j=-((3^(m+2):ℕ):ℤ) then .level (m+1)
   else if j < -((3^(m+2):ℕ):ℤ) then .zero else .one
  have S:c∈d0:=fun j r l=>by
   dsimp only[c] at l;by_cases D:j=0
   · rw[fp D] at l;cases l;subst D;refine⟨di _ _ _,Or.inl ⟨m+1,f7,?_⟩⟩
     have d:(dh c 0 m)[0]'(by simp[dh])=.level (m+1):=(by rw[dj _ _ _ 0 (by positivity)];simp[c])
     exact d▸f4 _
   · rw[eX D] at l;by_cases w:j=-((3^(m+2):ℕ):ℤ)
     · rw[fp w] at l;cases l
       have d:dh c j (m+1)=dL (3^(m+3)) .zero:=
        fa (by simp[dh]) fun k C _=>by
         have H:k<3^(m+3):=by simpa[dh] using C
         rw[dj _ _ _ k H,e6];dsimp only[c];have F:0<3^(m+2):=by positivity
         have e:3^(m+3)=3*3^(m+2):=hW 3 (m+2);have E:j-((3^(m+3)-k:ℕ):ℤ)<
          -((3^(m+2):ℕ):ℤ):=(by rw[w,Nat.cast_sub (by omega)];omega);rw[eX (by omega),eX E.ne,fp E]
       refine⟨di _ _ _,Or.inr ?_⟩
       unfold dh at d;rw[d,lG];simp only[↓reduceIte];exact g5 (by omega) (by omega)
     · rw[eX w] at l;split_ifs at l
  let d:ℤ→e5:=fun j=>if j=0 then .level m else .one
  have L:d∈d0:=(q.2 d).mpr fun j=>by
   by_cases E:j=0
   · subst E;rcases(q.2 c).mp S 0 with⟨i,J,D,I⟩;have P:(T i).1.length≤M:=(q.1 i).2.trans (Q _)
     refine⟨i,J,fun k=>?_,by simpa[d,c] using I⟩
     rw[←D k];have H:=k.2;have e:-((3^(m+2):ℕ):ℤ)<0-((T i).1.length:ℤ)+(k.1:ℤ):=by omega
     have F:0-((T i).1.length:ℤ)+(k.1:ℤ)≠0:=by omega
     simp only[d,c,F,e.ne',not_lt.mpr e.le,↓reduceIte]
   · rcases(q.2 (fun _=>.one)).mp G 0 with⟨i,J,D,I⟩;by_cases X:0<j∧j≤((T i).1.length:ℤ)
     · rcases(q.2 c).mp S j with⟨U,P,F,e⟩;have W:(T U).1.length≤M:=(q.1 U).2.trans (Q _)
       refine⟨U,P,fun k=>?_,by
        have w:j≠-((3^(m+2):ℕ):ℤ):=by omega
        have O:¬(j < -((3^(m+2):ℕ):ℤ)):=by omega
        dsimp only[c] at e;rw[eX E,eX w,eX O] at e
        simpa only[d,eX E] using e⟩
       rw[←F k];have H:=k.2;have V:-((3^(m+2):ℕ):ℤ)<j-((T U).1.length:ℤ)+(k.1:ℤ):=by omega
       simp only[d,c,V.ne',not_lt.mpr V.le,↓reduceIte]
     · refine⟨i,J,fun k=>?_,by simpa[d,E] using I⟩
       rw[←D k];have H:=k.2;simp only[d,show j-((T i).1.length:ℤ)+(k.1:ℤ)≠0 by omega,↓reduceIte]
  have e:dh d 0 m=dL (3^(m+2)) .one:=
   fa (by simp[dh]) fun k C _=>by
    have H:k<3^(m+2):=by simpa[dh] using C
    rw[dj _ _ _ k H,e6];dsimp only[d];rw[eX (by omega)]
  rcases(L 0 m (by simp[d])).2 with⟨r,_,C⟩|w
  · unfold dh at e;rw[e] at C;cases ix C
  · unfold dh at e;rw[e] at w;simp[lG] at w
 have A:en d0:=
  bj o.2.2 fun u v _ _ ⟨x,C,l⟩ ⟨y,d,q⟩=>by
   let M:=dl v
   refine⟨3^(M+2)+1,fun g w=> ⟨ds x u.length (g-1) M v,
     (dt x y u.length (g-1) M v f7 (by omega) q).1 C d,
     fun i=>by simp only[ds,eP,Nat.cast_lt.mpr i.2,↓reduceIte];simpa only[eP] using l i,
     fun i=>by
      have e:1≤g:=(lZ 1 _).trans w;have c:u.length+(g-1)+1=u.length+g:=by omega
      dsimp only[ds];rw[eX (by omega),eX (by omega),eX (by omega),fp (by have:=i.2;omega)]
      simp only[c,eD,eC,show(((u.length+g:ℕ):ℤ)+(i.1:ℤ)-((u.length+g:ℕ):ℤ)).toNat =
        i.1 by omega,eG i.2,eT]⟩⟩
 have B:∀ n:ℕ,en (dM d5 n):=fun n=>
  bj (a7 d5 n)
   fun u v _ _ ⟨x,C,l⟩ ⟨y,d,q⟩=>by
    let M:=max (dl v) ((dI n).sup fun i=>i.unpair.1+1)
    have D:∀ i<n,i.unpair.1<M:=fun i E=>
     eO (fE _) ((fG (f:=fun i=>i.unpair.1+1) (eN.mpr E)).trans (fg _ _))
    refine⟨3^(M+2)+1,fun g w=> ⟨ds x u.length (g-1) M v,
      (dt x y u.length (g-1) M v (fm _ _) (by omega) q).2 n D C d,
      fun i=>by simp only[ds,eP,Nat.cast_lt.mpr i.2,↓reduceIte];simpa only[eP] using l i,
      fun i=>by
       have e:1≤g:=(lZ 1 _).trans w;have c:u.length+(g-1)+1=u.length+g:=by omega
       dsimp only[ds];rw[eX (by omega),eX (by omega),eX (by omega),fp (by have:=i.2;omega)]
       simp only[c,eD,eC,show(((u.length+g:ℕ):ℤ)+(i.1:ℤ)-((u.length+g:ℕ):ℤ)).toNat =
         i.1 by omega,eG i.2,eT]⟩⟩
 exact⟨o,Z,Y,s,K,A,B⟩
private def du : DecidableEq e5 :=
  fun a b => decidable_of_iff (db a = db b)
    ⟨fun h => by simpa only [dc] using fD ee h,
      fD db⟩
private lemma dv [DecidableEq e5] {M : ℕ} {x : ℤ → e5} (hx : x ∈ eo M) (L : ℕ) :
 ((dI L).filter fun j : ℕ => x (j : ℤ) = CascadeSym.level 0).card ≤
 2 * 3 ^ (M + 1) + 9 * ((dI L).filter fun j : ℕ => x (j : ℤ) = iV).card := by
 let R:ℕ:=3^(M+1);have aq:0<R:=by positivity
 let c:ℕ→ℕ:=fun k=>match x (k:ℤ) with|.level r=>3^(r+2)|_=>0
 let g:ℕ→ℕ→ℕ:=fun a b=>((eu a b).filter fun i:ℕ=>x (i:ℤ)=iV).card
 let H:fw ℕ:=(dI L).filter fun k=> R≤k∧3≤c k∧c k≤3*g (k-c k) k
 have e:∀ k∈H,R≤k∧k<L∧c k≤k∧3≤c k ∧ c k≤3*g (k-c k) k:=by
  intro k hk;rcases eJ.mp hk with⟨w,l,q,y⟩;have o:c k≤R:=by
   dsimp only[c];match hxk:x (k:ℤ) with
   | .zero=>simp[c,hxk] at q
   | .one=>simp[c,hxk] at q
   | .level r=>have A:r<M:=hx.2 (k:ℤ) r hxk;exact g5 (by omega) (by omega)
  exact⟨l,eN.mp w,o.trans l,q,y⟩
 have J:∀ d:ℕ,∀ r<M,M-r≤d→∀ j<L,x (j:ℤ)=CascadeSym.level r →
   2*j<3*R-3^(r+2)∨ ∃ k∈H,k≤j∧3^(r+2)≤c k∧2*(j-k)≤c k-3^(r+2):=by
  intro d;induction d with
  | zero=>intro r hr G;omega
  | succ d ih=>
   intro r hr G j F q;have N:3^(r+2)≤R:=g5 (by omega) (by omega);by_cases Y:j<R
   · exact Or.inl (by omega)
   · have C:R≤j:=Nat.le_of_not_lt Y;have o:c j=3^(r+2):=by simp[c,q]
     rcases(hx.1 (j:ℤ) r q).2 with⟨s,hsr,W⟩|A
     · rcases gd W with⟨u,X,w⟩;have T:u<3^(r+2):=by simpa[dh] using X
       rw[dj x (j:ℤ) r u T] at w;let y:ℕ:=j-(3^(r+2)-u)
       have l:x (y:ℤ)=CascadeSym.level s:=(by rw[←w];congr 1;omega);have O:s<M:=hx.2 (y:ℤ) s l
       have Q:3*3^(r+2)≤3^(s+2):=by
        calc
         3*3^(r+2)=3^(r+3):=(hW 3 (r+2)).symm
         _ ≤ 3^(s+2):=g5 (by omega) (by omega)
       have U:2*(j-y)≤3^(s+2)-3^(r+2):=by omega
       rcases ih s O (by omega) y (by omega) l with K|⟨k,B,V,hk3,cw⟩
       · have hsR:3^(s+2)≤R:=g5 (by omega) (by omega);exact Or.inl (by omega)
       · exact Or.inr ⟨k,B,by omega,by omega,by omega⟩
     · have w:(dh x (j:ℤ) r).countP dg =g (j-3^(r+2)) j:=by
        have l:∀(n:ℕ) (f:ℕ→Bool),(List.range n).countP f=((dI n).filter fun u=>f u=true).card:=by
         intro n f;induction n with
         | zero=>simp
         | succ n y=>
          dsimp only[dI] at y ⊢;rw[jz,List.countP_append,List.countP_singleton,y,
           Finset.range_add_one,filter_insert]
          split_ifs with h<;>simp[h,card_insert_of_notMem,kl]
        unfold dh;rw[List.countP_map,l]
        have y:((eu (j-3^(r+2)) j).filter fun i:ℕ=>x (i:ℤ)=iV)=
          ((dI (3^(r+2))).filter fun u=> (dg∘fun k=>x ((j:ℤ)-((3^(r+2)-k:ℕ):ℤ))) u =
            true).image (fun u=>j-(3^(r+2)-u)):=by
         ext i;simp only[eJ,fP,ff,Function.comp_apply,eN]
         have V:∀ s,dg s=true↔s=iV:=fun s=>by
          cases s<;>simp[dg]
         simp_rw[V]
         refine⟨fun⟨⟨T,U⟩,K⟩=>⟨i-(j-3^(r+2)),⟨by omega,?_⟩,by omega⟩,
          fun⟨u,⟨X,Q⟩,O⟩=>⟨⟨by omega,by omega⟩,?_⟩⟩
         · rw[←K];congr 1;omega
         · rw[←O,←Q];congr 1;omega
        dsimp only[g];rw[y,Finset.card_image_of_injOn fun O T Q U V=>by
         have:=eN.mp (eJ.mp T).1
         have:=eN.mp (eJ.mp U).1;omega]
       have l:j∈H:=eJ.mpr ⟨eN.mpr F,C,by
         rw[o];have:1≤3^r:=Nat.one_le_pow r 3 (by omega);have:3^(r+2)=9*3^r:=by ring
         omega,
        by rw[o,←w,hW 3 (r+1)];exact jB 3 A⟩
       exact Or.inr ⟨j,l,f7,by rw[o],by simp⟩
 have z:∀(n:ℕ) (S:fw ℕ),S.card≤n→S⊆H →
   ∃ D⊆S,iC (↑D) (fun d=>eu (d-c d) d)∧
    ∀ k∈S,∃ d∈D,c k≤c d ∧ ((eu (k-c k) k)∩(eu (d-c d) d)).Nonempty:=by
  intro n;induction n with
  | zero=>
   intro S hS _;rw[card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)]
   exact⟨∅,Subset.rfl,by simp,fun _ h=>by simp at h⟩
  | succ n ih=>
   intro S hS Y;by_cases y:S.Nonempty
   · let V:ℕ:=(S.image c).max' (y.image c)
     obtain⟨d,O,bq⟩:∃ d∈S,c d=V:= ff.mp (Finset.max'_mem (S.image c) (y.image c))
     let S':=S.filter fun k=> Disjoint (eu (k-c k) k) (eu (d-c d) d)
     have l:d∉S':=fun Q=>by
      have w:=(eJ.mp Q).2;have A:=e d (Y O);have o:d-1∈eu (d-c d) d:=fP.mpr ⟨by omega,by omega⟩
      exact lS.mp w o o
     have A:S'.card≤n:=by
      have:S'.card<S.card:=card_lt_card ⟨jK _ S,fun h=>l (h O)⟩
      omega
     rcases ih S' A ((jK _ S).trans Y) with⟨D',o,N,C⟩
     refine⟨insert d D',insert_subset_iff.mpr ⟨O,o.trans (jK _ S)⟩,?_,?_⟩
     · dsimp only[iC];rw[coe_insert,Set.pairwiseDisjoint_insert_of_notMem fun h=>l (o h)]
       exact⟨N,fun k hk=>(eJ.mp (o hk)).2.symm⟩
     · intro k W;by_cases w:Disjoint (eu (k-c k) k) (eu (d-c d) d)
       · rcases C k (eJ.mpr ⟨W,w⟩) with⟨d',Q,T,U⟩;exact⟨d',lC Q,T,U⟩
       · rw[Finset.not_disjoint_iff_nonempty_inter] at w
         exact⟨d,mem_insert_self d D',bq▸Finset.le_max' _ _ (fC c W),w⟩
   · rw[Finset.not_nonempty_iff_eq_empty.mp y];exact⟨∅,Subset.rfl,by simp,fun _ h=>by simp at h⟩
 rcases z H.card H f7 Subset.rfl with⟨D,E,Z,I⟩
 let L0:=(dI L).filter fun j:ℕ=>x (j:ℤ)=CascadeSym.level 0;let t:=L0.filter fun j=>j<2*R
 let m:=L0.filter fun j=>¬ j<2*R
 have hlo:t.card≤2*R:=(card_le_card fun j w=>eN.mpr (eJ.mp w).2).trans (by rw[f9])
 have v:m⊆D.biUnion fun d=>eu (d-c d) (d+2*c d):=by
  intro j w;rcases eJ.mp w with⟨o,A⟩;rcases eJ.mp o with⟨F,q⟩;have N:0<M:=hx.2 (j:ℤ) 0 q
  rcases J M 0 (by omega) (by omega) j (eN.mp F) q with y|⟨k,B,C,_,O⟩
  · omega
  · rcases I k B with⟨d,q,cw,⟨u,X⟩⟩;have F:=fP.mp (mem_of_mem_inter_left X)
    have Q:=fP.mp (mem_of_mem_inter_right X);have l:=e k B
    exact j3.mpr ⟨d,q,fP.mpr ⟨by omega,by omega⟩⟩
 have cM:m.card≤∑ d∈D,3*c d:=
  (card_le_card v).trans (card_biUnion_le.trans (e4 fun d G=>by
   have:=e d (E G);rw[mb];omega))
 have P:∑ d∈D,c d≤3*((dI L).filter fun j:ℕ=>x (j:ℤ)=iV).card:=by
  calc
   ∑ d∈D,c d≤∑ d∈D,3*g (d-c d) d:= e4 fun d G=>(e d (E G)).2.2.2.2
   _ = 3*∑ d∈D,((eu (d-c d) d).filter fun i:ℕ=>x (i:ℤ)=iV).card:=
     (gP _ _ _).symm
   _ = 3*(D.biUnion fun d=> (eu (d-c d) d).filter fun i:ℕ=>x (i:ℤ)=iV).card:=by
     rw[card_biUnion fun q T o U l=> (Z T U l).mono (jK _ _) (jK _ _)]
   _ ≤ 3*((dI L).filter fun j:ℕ=>x (j:ℤ)=iV).card:=
     jB 3 (card_le_card fun i q=>by
      rcases j3.mp q with⟨d,G,o⟩;rcases eJ.mp o with⟨l,K⟩
      have:=e d (E G);have:=fP.mp l
      exact eJ.mpr ⟨eN.mpr (by omega),K⟩)
 have an:L0.card=t.card+m.card:=(Finset.card_filter_add_card_filter_not (p:=fun j=>j<2*R)).symm
 rw[←gP] at cM;have h3z:=jB 3 P;change L0.card≤2*R+9*_;omega
private def dw : ℕ → ℕ
  | 0 => 0
  | k + 1 => if (k + 1) % 3 = 0 then 1 + dw ((k + 1) / 3) else 0
private lemma dx {k : ℕ} (h : k % 3 ≠ 0) : dw k = 0 := by
 cases k with
 | zero=>simp at h
 | succ n=>simp[dw,h]
private lemma dy {k : ℕ} (hk : 0 < k) : dw (3 * k) = 1 + dw k := by
 obtain⟨n,a⟩:∃ n,3*k=n+1:=⟨3*k-1,by omega⟩;rw[a,dw,fp (by omega),show(n+1)/3=k by omega]
private lemma dz : ∀ {r k : ℕ}, 0 < k → 3 ^ r ∣ k → r ≤ dw k
 | 0, _, _, _ => lR _
 | r + 1, k, hk, hdvd => by
   rw[hW] at hdvd;rcases hdvd with⟨q,hq⟩;rw[gY] at hq
   have hq_pos:0<3^r*q:=by by_contra h0;simp only[not_lt,Nat.le_zero] at h0;omega
   rw[hq,dy hq_pos];have:=dz hq_pos (dvd_mul_right (3^r) q);omega
private lemma dA (A : ℝ) (M : ℕ) (p : 1 ≤ M) :
    let a : ℕ → ℝ := fun r => if r = 0 then A else -((r + 1 : ℕ) : ℝ)
    ((3 ^ (M + 1) : ℕ) : ℝ) * ((2 / 3) * A - 5 / 6) ≤
      ∑ k ∈ dI (3 ^ (M + 1)), a (if k = 0 then M else dw k) := by
 intro a
 suffices ∀ m:ℕ,1≤m →
   ∑ k∈dI (3^(m+1)),a (if k=0 then m else dw k)=((3^(m+1):ℕ):ℝ)*((2/3)*A-5/6)+3/2 by
  have d:(0:ℝ)≤3/2:=by norm_num
  linarith only[this M p,d]
 intro m hm;induction m with
 | zero=>omega
 | succ m ih=>
  have c:∀(N:ℕ) (f:ℕ→ℝ),
    ∑ k∈dI (3*N),f k =(∑ q∈dI N,f (3*q))+(∑ q∈dI N,f (3*q+1))+ (∑ q∈dI N,f (3*q+2)):=fun N f=>by
   induction N with
   | zero=>simp
   | succ N d=>rw[show 3*(N+1)=3*N+1+1+1 by omega,gF,gF,gF,d,gF,gF,gF];ring
  rw[show 3^(m+1+1)=3*3^(m+1) by rw[hW],c]
  have n:∀ q∈dI (3^(m+1)),
    a (if 3*q+1=0 then m+1 else dw (3*q+1))=A:=fun q _=>by
   simp[a,dx (by omega:(3*q+1) % 3≠0)]
  have o:∀ q∈dI (3^(m+1)),
    a (if 3*q+2=0 then m+1 else dw (3*q+2))=A:=fun q _=>by
   simp[a,dx (by omega:(3*q+2) % 3≠0)]
  have h0:∀ q∈dI (3^(m+1)),
    a (if 3*q=0 then m+1 else dw (3*q))=
     (if q=0 then -(m+2:ℝ) else (if dw q=0 then -(2:ℝ) else
       a (if q=0 then m else dw q)-1)):=fun q _=>by
   by_cases e:q=0
   · subst e;simp[a];ring
   · simp only[show 3*q≠0 by omega,e,↓reduceIte,dy (jg e)];by_cases j:dw q=0
     · simp[j,a];norm_num
     · simp[a,j];ring
  rw[eS rfl n,eS rfl o,f5,f9,fo];cases m with
  | zero=>
   simp only[md,gF,kJ,kA,eP,Nat.reduceMul]
   have l:dw 3=1:=(by rw[dw,fp rfl];exact fD (1+·) (dx (by omega)))
   have d:dw 6=1:=(by rw[dw,fp rfl];exact fD (1+·) (dx (by omega)))
   simp only[a,Nat.reduceEqDiff,↓reduceIte,l,d];push_cast;ring
  | succ r=>
   have g:=ih (by omega)
   have h:∀ q∈dI (3^(r+2)),
     a (if 3*q=0 then r+2 else dw (3*q))=
      a (if q=0 then r+1 else dw q)-1 - (if q % 3≠0 then A+1 else 0):=fun q _=>by
    by_cases e:q=0
    · subst e;simp[a];ring
    · simp only[show 3*q≠0 by omega,e,↓reduceIte,dy (jg e)];by_cases d:q % 3=0
      · have j:dw q≠0:=by
         have:1≤dw q:=dz (jg e) (by rw[md];exact ks d)
         omega
        simp[d,a,j];ring
      · simp[d,dx d,a];ring
   have b:∑ q∈dI (3^(r+2)),(if q % 3≠0 then (A+1) else 0)=2*((3^(r+1):ℕ):ℝ)*(A+1):=by
    rw[show 3^(r+2)=3*3^(r+1) by rw[hW],c]
    have j:∀ q∈dI (3^(r+1)),(if(3*q) % 3≠0 then A+1 else 0)=0:= fun q _=>by simp
    have d:∀ q∈dI (3^(r+1)),(if(3*q+1) % 3≠0 then A+1 else 0)=A+1:= fun q _=>by simp
    have l:∀ q∈dI (3^(r+1)),(if(3*q+2) % 3≠0 then A+1 else 0)=A+1:= fun q _=>by simp
    rw[eS rfl j,eS rfl d,eS rfl l];simp only[sum_const_zero,eP,f5,f9,fo];ring
   rw[eS rfl h,iu,iu,g,b,f5,f9,fo];simp only[show 3^(r+2)=3*3^(r+1) by rw[hW]];push_cast;ring
private lemma dB : Summable (fun m : ℕ => exp (-((m + 2 : ℕ) : ℝ))) ∧
 (∑' m : ℕ, exp (-((m + 2 : ℕ) : ℝ))) < 4 / 15 ∧ exp (-2) < 4 / 25 := by
 have g:(5/2:ℝ)≤exp 1:=(by have e:=Real.quadratic_le_exp_of_nonneg (ll:(0:ℝ)≤1);linarith only[e])
 have b:exp 2=exp 1*exp 1:=by rw[←fN];norm_num
 have j:(25/4:ℝ)<exp 2:=by
  have e:(5/2:ℝ)<exp 1:=(by have f:=kQ (ll:(0:ℝ)≤1) 4;simp[kC,Nat.factorial] at f;linarith only[f])
  rw[b];nlinarith only[e]
 have c:exp (-2)<4/25:=(by rw[mc,inv_eq_one_div,div_lt_iff₀ (eE 2)];linarith only[j])
 have k:=b4 (γ:=1) fr
 have h:∀ m:ℕ,exp (-((m+2:ℕ):ℝ))=
   exp (-1)*exp (-((m+1:ℕ):ℝ)*1):=fun m=>by
  rw[←fN];congr 1;push_cast;ring
 simp_rw[h];refine⟨k.1.mul_left _,?_,c⟩
 rw[tsum_mul_left,k.2];have d:exp (-1)*(exp (-1)/(1-exp (-1)))=1/(exp 2-exp 1):=by
  have e:=(eE 1).ne';have l:exp 2-exp 1≠0:=by rw[b];nlinarith only[g]
  have n:1-exp (-1)≠0:=(by have:exp (-1)<1:=gO.mpr (by norm_num);linarith);rw[mc,b];field_simp
 have a:(15/4:ℝ)<exp 2-exp 1:=by
  have f:=kQ (ll:(0:ℝ)≤1) 4;simp[kC,Nat.factorial] at f;rw[b];nlinarith only[f]
 rw[d,div_lt_div_iff₀ (by linarith only[a]) (by norm_num)];linarith only[a]
private lemma dC {a : Type*} [CommMonoid a] (n : ℕ) (f : ℕ → a) :
 ((List.range n).map f).prod = ∏ i ∈ dI n, f i := by
 induction n with
 | zero=>simp
 | succ k ih=>rw[jz,ig,iw,ih,ky];simp
private lemma dD (A : ℝ) (n : ℕ) (s : e5) : d4 (dM d5 n) (d9 A) s = dN (dM d5 n) (d9 A) := by
 let Y:=dM d5 n;let v:=d9 A;refine fB (k4 (d4 Y v) s) (fx fun b=>?_)
 let M:ℕ:=max (max (dk s) (dk b)) ((dI n).sup fun i=>i.unpair.1+1)
 have hsM:∀ m,s=.level m→m<M:=fun m W=>by
  subst W;exact kr (fE m) ((fm _ _).trans (fm _ _))
 have c2:∀ i<n,i.unpair.1<M:=fun i Z=>
  eO (fE _) ((fG (f:=fun i=>i.unpair.1+1) (eN.mpr Z)).trans (fg _ _))
 let K:ℕ:=3^(M+2);let g:ℕ:=2*K+3
 let U:ℝ:=match s with
  | .zero=>-10*A
  | .one=>0
  | .level 0=>A
  | .level (r+1)=>-((r+2:ℕ):ℝ)
 let I:ℝ:=v (fun _=>.level M);let E:ℝ:=U+2*(K:ℝ)*(-10*A)+2*I
 have T:∀ L≥1,ofReal (exp E)*dR Y v b L ≤ dR Y v s (L+g):=by
  intro L hL
  let e:(ℤ→e5)→e7 e5:=fun y=> (([s]++dL K .zero++[.level M])++au y 0 L)++ (dL K .zero++[.level M])
  have a:∀ y,(e y).length=L+g:=fun y=>by
   simp[e,av];omega
  have l:∀(y:ℤ→e5) (r:ℕ) (p:r<L+g),
    (e y)[r]'(by rw[a];exact p)=if r=0 then s else if r≤K then .zero else if r=K+1 then .level M
     else if r<K+2+L then y (((r-(K+2):ℕ):ℤ))
     else if r<2*K+2+L then .zero
     else .level M:=by
   intro y r p;dsimp only[e];by_cases H:r=0
   · subst H;simp
   · by_cases C:r≤K
     · simp only[H,C,↓reduceIte]
       rw[eF (by simp[av];omega),eF (by simp;omega),eF (by simp;omega),eH (by simp;omega),e6]
     · by_cases F:r=K+1
       · simp only[F,↓reduceIte];rw[eF (by simp[av]),eF (by simp),eH (by simp)];simp
       · by_cases R:r<K+2+L
         · simp only[H,C,F,R,↓reduceIte];rw[eF (by simp[av];omega),eH (by simp;omega),a3]
           simp only[eK,e8,eL,eP];congr 1;omega
         · by_cases V:r<2*K+2+L
           · simp only[H,C,F,R,V,↓reduceIte];rw[eH (by simp[av];omega),eF (by simp[av];omega),e6]
           · simp only[H,C,F,R,V,↓reduceIte];rw[eH (by simp[av];omega),eH (by simp[av];omega)];simp
  let h:{y:ℤ→e5//y∈Y∧dP^[L] y=y∧y 0=b}→
    {z:ℤ→e5//z∈Y∧dP^[L+g] z=z∧z 0=s}:=fun y=>
   let z:ℤ→e5:=fun j=>
    (e y.1)[(j % ((L+g:ℕ):ℤ)).toNat]'(by
     rw[a];have c:(0:ℤ)<((L+g:ℕ):ℤ):=gB.mpr (by omega)
     have:=fV j c
     have:=fi j c.ne';omega)
   have Q:dP^[L+g] z=z:=funext fun j=>by
    dsimp only[z];simp only[aa,lc]
   have O:∀ r (p:r<L+g),z (r:ℤ)=(e y.1)[r]'((a y.1).symm▸p):=
    fun r p=>by
     dsimp only[z];congr 1
     rw[fT (by omega) (by omega),gc]
   ⟨z,fun i Z ⟨o,q⟩=>by
    have N:∃ m<M,(d5 i).length=3^(m+2)+1 ∧ (∀ r≥m+1,CascadeSym.level r∉d5 i)∧
      z (o+((3^(m+2):ℕ):ℤ))=.level m:=by
     have B:=c2 i Z
     let k:Bool:=Nat.ble (3^(i.unpair.1+1))
      ((d8 (i.unpair.1+3) (3^(i.unpair.1+2)) i.unpair.2).countP dg)
     have w:d5 i=if k=true then
       dL 9 kI++[CascadeSym.level 0]
      else d8 (i.unpair.1+3) (3^(i.unpair.1+2)) i.unpair.2 ++ [CascadeSym.level i.unpair.1]:=rfl
     by_cases G:k=true
     · rw[w,fp G] at q ⊢;refine⟨0,by omega,by simp,fun r p W=>?_,by simpa using q ⟨9,by simp⟩⟩
       rcases l2.mp W with C|F
       · cases ix C
       · simp at F;omega
     · rw[w,eX G] at q ⊢;let D:=d8 (i.unpair.1+3) (3^(i.unpair.1+2)) i.unpair.2
       have c:D.length=3^(i.unpair.1+2):=dd _ _ _;refine⟨i.unpair.1,B,by simp[D,c],fun r p W=>?_,?_⟩
       · rcases l2.mp W with S|J
         · exact de _ _ r p S
         · simp at J;omega
       · have C:=q ⟨3^(i.unpair.1+2),by
          rw[eK,dd,e8];omega⟩
         rw[eC,eH (c.le)] at C;simpa only[c,fO,ip] using C
    rcases N with⟨m,hmM,aq,J,cw⟩;have hmK:3^(m+2)≤K:=g5 (by omega) (by omega);let P:ℤ:=((L+g:ℕ):ℤ)
    let j:=o+((3^(m+2):ℕ):ℤ);let r:ℕ:=(j % P).toNat;have X:r<L+g:=by
     have:=fV j (show 0<P by simp[P];omega)
     have:=fi j (show P≠0 by simp[P];omega);omega
    have B:(r:ℤ)=j % P:=gj (fi j (show P≠0 by simp[P];omega))
    have c:z j=(e y.1)[r]'(by rw[a];exact X):=by dsimp[z,r,P]
    rw[l y.1 r X] at c;rw[cw] at c
    have D:∀ d:ℕ,1≤d→d≤3^(m+2)→z (j-(d:ℤ))=.level M→False:=
     fun d k w he=>by
      have:=q ⟨3^(m+2)-d,by omega⟩
      rw[show o+((3^(m+2)-d:ℕ):ℤ)=j-(d:ℤ) by omega,he] at this;exact J M (by omega) (this▸j0 _ _)
    by_cases H:r=0
    · refine D 1 (by omega) (Nat.one_le_pow _ 3 (by omega)) ?_
      dsimp only[z];have G:((j-1) % P).toNat=L+g-1:=by
       have k:=(jU j P).symm;rw[←B,H,fQ,gq] at k
       have:j-1=(j/P-1)*P+((L+g-1:ℕ):ℤ):=by
        have w:P=((L+g:ℕ):ℤ):=rfl;rw[kg] at k;rw[sub_mul,g6];omega
       rw[this,jE,fT (by omega) (by dsimp[P];omega),gc]
      have S:0<K:=by positivity
      have w:z (j-1)=(e y.1)[L+g-1]'(by rw[a];omega):=(by dsimp only[z];congr 1);change z (j-1)=_;
       rw[w,l y.1 (L+g-1) (by dsimp[g];omega)];split_ifs<;>first|rfl|(dsimp[g] at *;omega)
    · rw[eX H] at c;by_cases C:r≤K
      · rw[fp C] at c;cases c
      · rw[eX C] at c;by_cases F:r=K+1
        · rw[fp F] at c;injection c with hm';omega
        · rw[eX F] at c;by_cases R:r<K+2+L
          · rw[fp R] at c;let t:=r-(K+2);by_cases hts:t<3^(m+2)
            · refine D (t+1) (by omega) (by omega) ?_
              have G:((j-((t+1:ℕ):ℤ)) % P).toNat=K+1:=by
               have k:((t+1:ℕ):ℤ) % P=((t+1:ℕ):ℤ):= fT (eU _) (by dsimp[P,g];omega)
               rw[iT,←B,k,show(r:ℤ)-((t+1:ℕ):ℤ)=((K+1:ℕ):ℤ) by dsimp[t];omega,
                fT (eU _) (by dsimp[P,g];omega),
                gc]
              have w:z (j-((t+1:ℕ):ℤ))=(e y.1)[K+1]'(by rw[a];dsimp[g];omega):=by
               dsimp only[z];congr 1
              have S:0<K:=by positivity
              rw[w,l y.1 (K+1) (by dsimp[g];omega),eX (by omega),eX (by omega),fp rfl]
            · apply y.2.1 i Z
              refine⟨((t-3^(m+2):ℕ):ℤ),fun k=>?_⟩
              have d1:k.1≤3^(m+2):=by have:=k.2;omega
              rw[←q k];let u:=t-3^(m+2)+k.1;have G:((o+(k.1:ℤ)) % P).toNat=K+2+u:=by
               have:o+(k.1:ℤ)=j-((3^(m+2)-k.1:ℕ):ℤ):=by omega
               have bq:((3^(m+2)-k.1:ℕ):ℤ) % P=((3^(m+2)-k.1:ℕ):ℤ):= fT (eU _) (by dsimp[P,g];omega)
               rw[this,iT,←B,bq,show(r:ℤ)-((3^(m+2)-k.1:ℕ):ℤ)=((K+2+u:ℕ):ℤ) by
                 dsimp[t,u];omega,
                fT (eU _) (by dsimp[P,g];omega),
                gc]
              have w:z (o+(k.1:ℤ))=(e y.1)[K+2+u]'(by rw[a];dsimp[g,u,t];omega):=by
               dsimp only[z];congr 1
              rw[w,l y.1 (K+2+u) (by dsimp[g,u,t];omega)];have htu:u<L:=by dsimp[u,t];omega
              have c1:K+2+u≠0:=by omega
              have dq:¬(K+2+u≤K):=by omega
              have cM:K+2+u≠K+1:=by omega
              have an:K+2+u<K+2+L:=by omega
              simp only[c1,dq,cM,an,↓reduceIte,jt];exact fD y.1 (by dsimp only[u];omega)
          · rw[eX R] at c;by_cases V:r<2*K+2+L
            · rw[fp V] at c;cases c
            · rw[eX V] at c;injection c with hm';omega,
    Q,
    by
      rw[show z 0=(e y.1)[0]'(by rw[a];omega) from O 0 (by omega),
      l y.1 0 (by omega),fp rfl]⟩
  have D:gJ h:=fun o k he=>by
   have J:=fD Subtype.val he;ext j
   rw[bb o.2.2.1 (by omega:0<L) j,bb k.2.2.1 (by omega:0<L) j];let t:=(j % (L:ℤ)).toNat
   have N:t<L:=by
    have:=fV j (by omega:(0:ℤ)<L)
    have:=fi j (by omega:(L:ℤ)≠0);omega
   rw[show j % (L:ℤ)=(t:ℤ) from (gj (fi j (by omega))).symm];have B:=jC J (((K+2+t:ℕ):ℤ))
   have c:∀ y:{y:ℤ→e5//y∈Y∧dP^[L] y=y∧y 0=b},
     (h y).1 (((K+2+t:ℕ):ℤ))=y.1 (t:ℤ):=fun y=>by
    dsimp only[h];have G:(((K+2+t:ℕ):ℤ) % ((L+g:ℕ):ℤ)).toNat=K+2+t:=by
     have q:K+2+t<L+g:=by dsimp[g];omega
     rw[fT (eU _) (Nat.cast_lt.mpr q),gc]
    have S:0<K:=by positivity
    have w:(h y).1 (((K+2+t:ℕ):ℤ))=(e y.1)[K+2+t]'(by rw[a];dsimp[g];omega):=by
     dsimp only[h];congr 1
    change(h y).1 (((K+2+t:ℕ):ℤ))=_;rw[w,l y.1 (K+2+t) (by dsimp[g];omega)];have H:K+2+t≠0:=by omega
    have C:¬(K+2+t≤K):=by omega
    have F:K+2+t≠K+1:=by omega
    have R:K+2+t<K+2+L:=by omega
    simp only[H,C,F,R,↓reduceIte,jt]
   rw[←c o,←c k];exact B
  dsimp only[dR,gurevichPartition];rw[←f2]
  refine(fA fun y=>?_).trans (fe D (fun z=>ofReal (exp (dH v (L+g) z.1))))
  rw[←fl (eE _).le,←fN];refine eM (f8.mpr (jD ?_))
  have S:0<K:=by positivity
  have Q:v (fun _=>s)=U:=by
   cases s with
   | zero | one=>rfl
   | level r=>cases r<;>rfl
  have C:v (fun _=>.level M)=I:=rfl
  have O:∀(r:ℕ) (p:r<L+g),(h y).1 (r:ℤ)=(e y.1)[r]'(a y.1▸p):=
   fun r p=>by
    dsimp only[h];congr 1
    rw[fT (by omega) (by omega),gc]
  have F:∀ r<L+g,v (dP^[r] (h y).1)=if r=0 then U else if r≤K then -10*A else if r=K+1 then I
    else if r<K+2+L then v (dP^[r-(K+2)] y.1)
    else if r<2*K+2+L then -10*A
    else I:=fun r p=>by
   have c:∀ x:ℤ→e5,v x=v (fun _=>x 0):=fun _=>rfl;rw[c (dP^[r] (h y).1)]
   simp only[aa,eP,O r p,l y.1 r p];split_ifs
   · exact Q
   · rfl
   · exact C
   · rw[c (dP^[r-(K+2)] y.1)];simp only[aa,eP]
   · rfl
   · exact C
  dsimp only[dH,birkhoffSum]
  rw[eS rfl fun r p=>F r (eN.mp p),show L+g=(((1+K+1)+L)+K)+1 by omega,hJ,hJ,hJ,hJ,hJ]
  have R:∀ r∈dI K,(if 1+r=0 then U else if 1+r≤K then -10*A else
    if 1+r=K+1 then I else if 1+r<K+2+L then v (dP^[1+r-(K+2)] y.1)
    else if 1+r<2*K+2+L then -10*A else I)=-10*A:=fun r p=>by
   have:=eN.mp p;split_ifs<;>first|rfl|omega
  have V:∀ t∈dI L,(if 1+K+1+t=0 then U else if 1+K+1+t≤K then -10*A
    else if 1+K+1+t=K+1 then I else if 1+K+1+t<K+2+L then v (dP^[1+K+1+t-(K+2)] y.1)
    else if 1+K+1+t<2*K+2+L then -10*A else I)=v (dP^[t] y.1):=
   fun t c=>by
    have:=eN.mp c
    simp[show ¬(1+K+1+t≤K) by omega,show 1+K+1+t≠K+1 by omega,show 1+K+1+t<K+2+L by omega,
     show 1+K+1+t-(K+2)=t by omega]
  have S:∀ r∈dI K,(if 1+K+1+L+r=0 then U else if 1+K+1+L+r≤K then
     -10*A else if 1+K+1+L+r=K+1 then I else
     if 1+K+1+L+r<K+2+L then v (dP^[1+K+1+L+r-(K+2)] y.1)
     else if 1+K+1+L+r<2*K+2+L then -10*A else I)=-10*A:=
   fun r p=>by have:=eN.mp p;split_ifs<;>first|rfl|omega
  rw[eS rfl R,eS rfl V,eS rfl S];have J:1+K≠0:=by omega
  have w:¬(1+K≤K):=by omega
  have G:1+K=K+1:=by omega
  have B:1+K+1+L+K≠0:=by omega
  have N:¬(1+K+1+L+K≤K):=by omega
  have q:1+K+1+L+K≠K+1:=by omega
  have c:¬(1+K+1+L+K<K+2+L):=by omega
  have H:¬(1+K+1+L+K<2*K+2+L):=by omega
  simp only[mB,jl,gq,f5,f9,fo];rw[fp trivial,eX J,eX w,fp G,eX B,eX N,eX q,eX c,eX H]
  dsimp only[E];ring
 exact be g (eE E) ((eV 1).mono T)
/-- One-symbol locally constant exponentially summable disproof on `cascadeShift`: for every
`A > 0`, `cascadePotential A` is continuous, locally Hölder (including uniform first variation
`k = 0`), uniformly vanishing-variation, bounded above, and strongly one-symbol exponentially
summable, with finite cylinder-independent upper Gurevich pressures; yet across every valid
transition presentation `(T, N)` and forbidden presentation `F`, the lower topological pressure
limit and intrinsic periodic Gurevich pressure are bounded by `log (7 / 2)` (and by `log (5 / 2)`
when `2 ≤ A`), while the return Gurevich, variational, intrinsic topological, upper Gurevich, and
upper topological pressure limits are all at least `(2 / 3) * A - 5 / 6` and possess an invariant
equilibrium state on `cascadeShift`. -/
theorem cascadeShift_oneSymbol_summable_disproof [TopologicalSpace CascadeSym]
    [DiscreteTopology CascadeSym] [MeasurableSpace CascadeSym]
    [MeasurableSingletonClass CascadeSym] {A : ℝ} (hA : 0 < A) :
    let φ := cascadePotential A
    let cap : ℝ := if 2 ≤ A then Real.log (5 / 2) else Real.log (7 / 2)
    Continuous φ ∧
      IsLocallyHolder φ ∧
      HasUniformVanishingVariation φ ∧
      IsBoundedAbove φ ∧
      IsUniformlyOneSummable φ ∧
      IsStronglyOneSummable φ ∧
      (∀ n : ℕ, ∀ s : CascadeSym,
        gurevichPressureAt (upperShift cascadeForbidden n) φ s =
          gurevichPressure (upperShift cascadeForbidden n) φ) ∧
      (∀ n : ℕ, gurevichPressure (upperShift cascadeForbidden n) φ < ⊤) ∧
      (∀ (T : ℕ → List CascadeSym × CascadeSym) (N : CascadeSym → ℕ),
        IsTransitionPresentation cascadeShift T N →
          (⨆ n : ℕ, topPressure (lowerShift T n) φ) ≤ (cap : EReal) ∧
            (∃ n : ℕ, ⊥ < topPressure (lowerShift T n) φ)) ∧
      gurevichPressure cascadeShift φ ≤ (cap : EReal) ∧
      (((2 / 3) * A - 5 / 6 : ℝ) : EReal) ≤ returnGurevichPressure cascadeShift φ ∧
      returnGurevichPressure cascadeShift φ ≤ variationalPressure cascadeShift φ ∧
      topPressure cascadeShift φ = variationalPressure cascadeShift φ ∧
      variationalPressure cascadeShift φ < ⊤ ∧
      (∀ F : ℕ → List CascadeSym, IsForbiddenPresentation cascadeShift F →
        (((2 / 3) * A - 5 / 6 : ℝ) : EReal) ≤ (⨅ n : ℕ, gurevichPressure (upperShift F n) φ) ∧
          (⨅ n : ℕ, topPressure (upperShift F n) φ) = variationalPressure cascadeShift φ) ∧
      (∃ μ : Measure (ℤ → CascadeSym), IsEquilibriumState cascadeShift φ μ) := by
 intro φ cap
 have mW:∀ x y:ℤ→e5,x 0=y 0→φ x=φ y:=fun x y h=>by
  dsimp only[φ,d9,cascadePotential];rw[h]
 have mR:Continuous φ:=by
  have g:φ=(fun s:e5=> match s with
    | .zero=>-10*A
    | .one=>0
    | .level 0=>A
    | .level (m+1)=>-((m+2:ℕ):ℝ))∘(fun x:ℤ→e5=>x 0):=rfl
  rw[g];exact continuous_of_discreteTopology.comp (i0 0)
 have hH:eB φ:=⟨1,fr,1/2,⟨by norm_num,by norm_num⟩,
  fun x y X _ _=>by rw[mW x y X,jq,abs_zero];positivity⟩
 have fv:em φ:=cv hH
 have nh:IsBoundedAbove φ:=⟨A,fun x=>by
  dsimp only[φ,d9,cascadePotential];cases x 0 with
  | zero=>linarith only[hA]
  | one=>exact hA.le
  | level r=>
    cases r with|zero=>exact f7|succ m=>
    have:(0:ℝ)≤((m+2:ℕ):ℝ):=eU _;linarith only[hA,this]⟩
 let h7:e5→ℝ:=fun s=>match s with
  | .zero=>-10*A | .one=>0 | .level 0=>A | .level (m+1)=>-((m+2:ℕ):ℝ)
 have D:ev φ:=by
  refine⟨h7,1/2,⟨by norm_num,by norm_num⟩,fun _=>f7,?_⟩
  let g:ℕ≃e5:=
   { toFun:=ee, invFun:=db,
     left_inv:=fun k=>by match k with | 0 | 1 | _+2=>simp[decodeCascadeSym,db],
     right_inv:=dc }
  rw[←Equiv.summable_iff g,←fU 3];have o:=(b4 (γ:=1/2) (by norm_num)).1
  refine iP (fun _=>(eE _).le) (fun m=>?_) o
  change exp (1/2*h7 (ee (m+3)))≤_;simp only[decodeCascadeSym,h7]
  refine f8.mpr ?_;push_cast;linarith
 have J:eA φ:=ct D
 classical
 have:Nonempty e5:=⟨.zero⟩
 have:Countable e5:=Function.Injective.countable (f:=db)
  fun a b h=>by
   have:=fD ee h
   rwa[dc,dc] at this
 have fu:∀ n:ℕ,dN (dM d5 n) φ<⊤:=fun n=>by
  rcases J with⟨s,I,hs⟩;exact gE ((aS _ φ).trans (aX _ I hs)) (iJ _)
 have e3:exp (-A)+2+(∑' m:ℕ,exp (-((m+2:ℕ):ℝ)))≤ exp cap:=by
  rcases dB with⟨_,p,o⟩;dsimp only[cap];split_ifs with hA2
  · rw[iz (by norm_num)]
    have:exp (-A)≤exp (-2):=f8.mpr (by linarith only[hA2])
    linarith only[this,o,p]
  · rw[iz (by norm_num)]
    have:exp (-A)≤1:=l7.mpr (by linarith only[hA])
    linarith only[this,p]
 let e:e5→ℝ:=fun s=>match s with
  | .zero=>-A | .one=>0 | .level 0=>0 | .level (m+1)=>-((m+2:ℕ):ℝ)
 have v:Summable (fun s:e5=>exp (e s))∧ (∑' s:e5,exp (e s))≤exp cap:=by
  let g:ℕ≃e5:=
   { toFun:=ee, invFun:=db,
     left_inv:=fun k=>by match k with | 0 | 1 | _+2=>simp[decodeCascadeSym,db],
     right_inv:=dc }
  have p:Summable (fun k:ℕ=>exp (e (g k))):=(by rw[←fU 3];exact dB.1)
  refine⟨(Equiv.summable_iff g).mp p,?_⟩
  rw[←Equiv.tsum_eq g,←p.sum_add_tsum_nat_add 3];have C:∑ i∈dI 3,exp (e (g i))=exp (-A)+2:=by
   simp only[gF,kJ,kA,eP,g,Equiv.coe_fn_mk,decodeCascadeSym,e,iI];ring
  have o:(∑' m:ℕ,exp (e (ee (m+3))))=(∑' m:ℕ,exp (-((m+2:ℕ):ℝ))):=mt fun m=>rfl
  change(∑ i∈dI 3,exp (e (g i)))+ (∑' m:ℕ,exp (e (ee (m+3))))≤exp cap;linarith only[C,e3,o]
 have E:∀ M L:ℕ,∀ x∈eo M,
   dH φ L x≤2*A*((3^(M+1):ℕ):ℝ)+ ∑ k∈dI L,e (x (k:ℤ)):=fun M L x hx=>by
  have g:(((dI L).filter fun j:ℕ=>x (j:ℤ)=CascadeSym.level 0).card:ℝ)≤
    2*((3^(M+1):ℕ):ℝ)+ 9*(((dI L).filter fun j:ℕ=>x (j:ℤ)=iV).card:ℝ):=by
   exact_mod_cast dv hx L
  have C:dH φ L x-∑ k∈dI L,e (x (k:ℤ))=
    A*(((dI L).filter fun j:ℕ=>x (j:ℤ)=CascadeSym.level 0).card:ℝ)-
     9*A*(((dI L).filter fun j:ℕ=>x (j:ℤ)=iV).card:ℝ):=by
   dsimp only[dH,birkhoffSum];rw[←iu]
   have o:∀ k∈dI L,φ (dP^[k] x)-e (x (k:ℤ))=
     (if x (k:ℤ)=.level 0 then A else 0)- (if x (k:ℤ)=.zero then 9*A else 0):=fun k _=>by
    have hl:φ (dP^[k] x)=d9 A (fun _=>x (k:ℤ)):=(by simp only[φ,cascadePotential,aa,eP])
    rw[hl];generalize x (k:ℤ)=c;cases c with
    | zero=>dsimp only[d9,cascadePotential,e];simp only[↓reduceIte,reduceCtorEq];ring
    | one=>dsimp only[d9,cascadePotential,e];simp only[reduceCtorEq,↓reduceIte,jq]
    | level r=>cases r with
     | zero=>dsimp only[d9,cascadePotential,e];simp only[↓reduceIte,reduceCtorEq,mn]
     | succ _=>
      dsimp only[d9,cascadePotential,e];simp only[CascadeSym.level.injEq,gb,reduceCtorEq,↓reduceIte]
      ring
   rw[eS rfl o,iu,←lO,←lO,f5,f5,fo,fo];ring
  nlinarith only[g,C,hA]
 have Z:∀ M:ℕ,dT (eo M) φ≤(cap:fW):=fun M=>by
  let p:ℝ:=exp (2*A*((3^(M+1):ℕ):ℝ))
  have o:∀ L:ℕ,dY (eo M) φ L ≤
    ofReal (p*(exp cap)^L):=fun L=>by
   have g:∀ w:{w:e7 e5//w.length=L},
     dU (eo M) φ w.1≤ofReal p * (w.1.map fun s=>ofReal (exp (e s))).prod:=fun w=>by
    refine fx fun x=>fx fun hx=>fx fun hr=>?_
    rw[w.2]
    have h8:(w.1.map fun s=>ofReal (exp (e s))).prod =ofReal (exp (∑ k∈dI L,e (x (k:ℤ)))):=by
     have hw:w.1=au x 0 L:=
      jF (w.2.trans (av x 0 L).symm) fun k O _=>by
       simpa[a3] using(hr ⟨k,O⟩).symm
     rw[hw,ko,ENNReal.ofReal_prod_of_nonneg fun _ _=>(eE _).le]
     have W:au x 0 L=(List.range L).map (fun k:ℕ=>x (k:ℤ)):=
      fa (by simp[au]) fun k _ _=>by
       simp only[au,gs,kM,ml,eP]
     simp only[W,ls,ju,dC]
    rw[h8,←fl (by positivity),←fN];exact eM (f8.mpr (E M L x hx))
   refine(fA g).trans ?_
   rw[f2,aU,←gD (fun _=>(eE _).le) v.1,←k8 (jH fun _=>(eE _).le),←fl (by positivity)]
   exact eM (eI (hG (jH fun _=>(eE _).le) v.2 L) (by positivity))
  change ed _≤_;simpa only[gp] using bc (by positivity) (eE cap) (fc o)
 have fn:∀(T:ℕ→e7 e5 × e5) (N:e5→ℕ),
   ea d0 T N → (⨆ n:ℕ,dT (dQ T n) φ)≤(cap:fW)∧ (∃ n:ℕ,⊥<dT (dQ T n) φ):=fun T N K=>by
  refine⟨fx fun n=>?_,?_⟩
  · let M:ℕ:=(dI n).sup fun i=>dk (T i).2
    have G:dQ T n⊆eo M:=fun x hx=>
     ⟨(K.2 x).mpr fun j=>by rcases hx j with⟨i,_,hm⟩;exact⟨i,hm⟩,fun j r R=>by
       rcases hx j with⟨i,hi,_,_,p⟩;rw[R] at p;have g:=fG (f:=fun i=>dk (T i).2) (eN.mpr hi)
       change dk (T i).2≤M at g;rw[←p,dk] at g
       omega⟩
    exact(aJ G φ).trans (Z M)
  · rcases(K.2 (fun _=>.one)).mp (fun _ _ h=>by cases h) 0 with⟨i,hm⟩;refine⟨i+1,eO (jN 0) ?_⟩
    have g:(fun _:ℤ=>kI)∈dQ T (i+1):= fun j=>⟨i,fE i,hm.1,fun k=>hm.2.1 k,hm.2.2⟩
    have hf:∀ L≥1,ofReal (1*(1:ℝ)^L)≤
      dY (dQ T (i+1)) φ L:=fun L _=>by
     let w:{w:e7 e5//w.length=L}:=⟨dL L .one,eL⟩;refine iF ?_ (jx w)
     refine gT (fun _=>.one) g (il (fun k=>by simp[w]) ?_)
     simp only[one_pow,gv,birkhoffSum,φ,cascadePotential,aa,sum_const_zero,iI,f7]
    rcases J with⟨s,I,hs⟩;have K:∀ᶠ L in gf,dY (dQ T (i+1)) φ L≠⊤:= fc fun L=>fR fz (aW _ I hs L);
     change _≤ed _;simpa only[Real.log_one] using bd fr fr ((eV 1).mono hf) K
 have hv:dN d0 φ≤(cap:fW):=by
  refine fx fun s=>?_
  have o:∀ L≥1,dR d0 φ s L ≤
    ofReal ((exp cap)^L):=fun L hL=>by
   by_cases gn:Nonempty {x:ℤ→e5//x∈d0∧dP^[L] x=x∧x 0=s}
   · have g:∀ x:ℤ→e5,x∈d0→dP^[L] x=x →
       x∈eo (dl (au x 0 L)):=
      fun x hx G=>⟨hx,fun j r R=>by
      rw[bb G (by omega:0<L) j] at R;let t:=(j % (L:ℤ)).toNat;have mU:t<L:=by
       have:=fV j (by omega:(0:ℤ)<L)
       have:=fi j (by omega:(L:ℤ)≠0);omega
      have p:CascadeSym.level r∈au x 0 L:=by
       have:(au x 0 L)[t]'(by rwa[av])=.level r:=by
        rw[a3,eP,show(t:ℤ)=j % (L:ℤ) from gj (fi j (by omega)),R]
       exact this▸f4 _
      exact dm p⟩
     have c2:∀ x:{x:ℤ→e5//x∈d0∧dP^[L] x=x∧x 0=s},
       dH φ L x.1≤∑ k∈dI L,e (x.1 (k:ℤ)):=fun x=>by
      let M:=dl (au x.1 0 L);have V:x.1∈eo M:=g x.1 x.2.1 x.2.2.1;refine gV fun ε G=>?_
      obtain⟨Q,U⟩:=jk (max 1 (2*A*((3^(M+1):ℕ):ℝ)/ε))
      have e2:1≤Q:=by exact_mod_cast ((fm _ _).trans U)
      have p:dH φ (Q*L) x.1=(Q:ℝ)*dH φ L x.1:=by
       clear U e2;induction Q with
       | zero=>simp[birkhoffSum]
       | succ q ih=>
        rw[lu,a8,ih,show dP^[q*L] x.1=x.1 from by
          clear ih;induction q with
          | zero=>simp only[ly,hX,id_eq]
          | succ r fL=>rw[lu,i5,x.2.2.1,fL]]
        push_cast;ring
      have nf:∑ k∈dI (Q*L),e (x.1 (k:ℤ))=(Q:ℝ)*∑ k∈dI L,e (x.1 (k:ℤ)):=by
       clear U e2 p;induction Q with
       | zero=>simp
       | succ q ih=>
        rw[lu,hJ,ih]
        have nn:∀ k,x.1 (((q*L+k:ℕ):ℤ))=x.1 (k:ℤ):=fun k=>by
         rw[bb x.2.2.1 (by omega:0<L) (((q*L+k:ℕ):ℤ)),bb x.2.2.1 (by omega:0<L) (k:ℤ)]
         push_cast;rw[jE]
        simp_rw[nn];push_cast;ring
      have hb:=E M (Q*L) x.1 V;rw[p,nf] at hb;have ni:(0:ℝ)<(Q:ℝ):=gB.mpr (by omega)
      have O:=(gQ G).mp ((fg _ _).trans U);nlinarith only[hb,O,ni,G]
     let p:{x:ℤ→e5//x∈d0∧dP^[L] x=x∧x 0=s}→
       {w:e7 e5//w.length=L}:=
      fun x=>⟨au x.1 0 L,av _ 0 L⟩
     have mX:gJ p:=fun U V he=>by
      have hw:=fD Subtype.val he
      ext j;rw[bb U.2.2.1 (by omega:0<L) j,bb V.2.2.1 (by omega:0<L) j];let t:=(j % (L:ℤ)).toNat
      have mU:t<L:=by
       have:=fV j (by omega:(0:ℤ)<L)
       have:=fi j (by omega:(L:ℤ)≠0);omega
      have hc:=fD (fun l=>l[t]?) hw;have O:(au U.1 0 L).length=L:=av _ _ _;have h2:(au V.1 0
       L).length=L:=av _ _ _;rw[eG (O.symm▸mU),eG (h2.symm▸mU),Option.some.injEq,a3,a3,eP] at hc;
       rwa[show(t:ℤ)=j % (L:ℤ) from gj (fi j (by omega))] at hc
     refine(fA fun x=>?_).trans ((fe mX (fun w=>(w.1.map fun c=>ofReal (exp (e c))).prod)).trans ?_)
     · have h8:((p x).1.map fun c=>ofReal (exp (e c))).prod =
         ofReal (exp (∑ k∈dI L,e (x.1 (k:ℤ)))):=by
        rw[ko,ENNReal.ofReal_prod_of_nonneg fun _ _=>(eE _).le]
        have W:(p x).1=(List.range L).map (fun k:ℕ=>x.1 (k:ℤ)):=
         fa (by simp[p,au]) fun k _ _=>by
          simp only[p,au,gs,kM,ml,eP]
        simp only[W,ls,ju,dC]
       rw[h8];exact eM (f8.mpr (c2 x))
     · rw[aU,←gD (fun _=>(eE _).le) v.1,←k8 (jH fun _=>(eE _).le)]
       exact eM (hG (jH fun _=>(eE _).le) v.2 L)
   · have:IsEmpty {x:ℤ→e5//x∈d0∧dP^[L] x=x∧x 0=s}:= not_nonempty_iff.mp gn
     simp[gurevichPartition]
  change ed _≤_
  simpa only[g6,gp] using bc fr
   (eE cap) ((eV 1).mono fun L hL=>by
    simpa only[g6] using o L hL)
 let B:ℝ:=(2/3)*A-5/6;have aq:(B:fW)≤eb d0 φ:=by
  let o:ℤ→e5:=fun j=>.level (dw (2*j+1).natAbs)
  have h5:o∈d0:=fun j m R=>by
   refine⟨di _ _ _,Or.inl ?_⟩
   let P:ℕ:=3^(m+2);have p:(0:ℤ)<(P:ℤ):=by positivity
   let g:ℤ:=((P+1)/2:ℕ);have U:2*g ≡ 1 [ZMOD (P:ℤ)]:=by
    have R:P % 2=1:=by
     dsimp only[P];induction (m+2) with
     | zero=>rfl
     | succ r ih=>rw[hW];omega
    change(2*g) % (P:ℤ)=1 % (P:ℤ)
    have:2*g=(P:ℤ)+1:=by dsimp[g];omega
    rw[this,show(P:ℤ)+1=1*(P:ℤ)+1 by ring,jE]
   let r:ℕ:=(((2*j+1)*g) % (P:ℤ)).toNat;have V:r<P:=by
    have:=fV ((2*j+1)*g) p
    have:=fi ((2*j+1)*g) p.ne';omega
   let d:ℕ:=if r=0 then P else r;have bq:1≤d∧d≤P:=by dsimp[d];split_ifs<;>omega
   have ew:(P:ℤ)∣2*(j-(d:ℤ))+1:=by
    have O:(P:ℤ)∣((2*j+1)*g-(d:ℤ)):=by
     rw[kW,iT];have R:(r:ℤ)=((2*j+1)*g) % (P:ℤ):= gj (fi _ p.ne');dsimp only[d];split_ifs with X
     · rw[←R,X];simp
     · rw[R,lQ,jq,kV]
    have h2:(P:ℤ)∣2*((2*j+1)*g-(d:ℤ)):=dvd_mul_of_dvd_right O 2
    have h3:(P:ℤ)∣(2*g-1)*(2*j+1):= ma (Int.ModEq.dvd U.symm) _;have C:=dvd_sub h2 h3
    rwa[show 2*((2*j+1)*g-(d:ℤ))-(2*g-1)*(2*j+1)= 2*(j-(d:ℤ))+1 by ring] at C
   have R:3^(m+2)∣(2*(j-(d:ℤ))+1).natAbs:= kd.mp (by simpa only[Int.dvd_natAbs] using ew)
   have na:m+2≤dw (2*(j-(d:ℤ))+1).natAbs:= dz (Int.natAbs_pos.mpr (by omega)) R
   refine⟨dw (2*(j-(d:ℤ))+1).natAbs,by omega,?_⟩
   let k:=P-d
   have cw:(dh o j m)[k]'(by simp[dh];dsimp[P] at bq k;omega)=.level (dw (2*(j-(d:ℤ))+1).natAbs):=by
    rw[dj _ _ _ k (by dsimp[P] at bq k;omega)];dsimp only[o];congr 3;dsimp[k,P] at bq ⊢;omega
   exact cw▸f4 _
  refine iF ?_ (k4 (fun s=>ed (d7 d0 φ s)) (.level 0))
  have hC:∀{y:fW}{b:ℝ},(∀ ε>(0:ℝ),((b-ε:ℝ):fW)≤y)→(b:fW)≤y:=by
   intro y b g;induction y using EReal.rec with
   | top=>exact le_top
   | bot=>exact absurd (g 1 fr) (not_le_of_gt (jN _))
   | coe r=>
    exact fI.mpr (gV fun ε G=>by linarith[fI.mp (g ε G)])
  refine hC fun ε G=>?_
  refine gC ?_
  rw[jr];intro U
  obtain⟨M,hU,hZ,mT⟩:∃ M≥1,U≤3^(M+1)∧ ((M+1:ℕ):ℝ)/((3^(M+1):ℕ):ℝ)≤ε:=by
   have g:Tendsto (fun M:ℕ=>((M+1:ℕ):ℝ)/((3:ℝ)^(M+1))) gf (nhds 0):=by
    have p:∀ M:ℕ,((M+1:ℕ):ℝ)/(3:ℝ)^(M+1)≤(2/3:ℝ)^(M+1):=
     fun M=>by
      rw[gQ (by positivity),div_pow,div_mul_cancel₀ _ (by positivity:((3:ℝ)^(M+1))≠0)]
      exact_mod_cast (l3 (n:=M+1) (by omega:1<2)).le
    exact squeeze_zero (fun _=>by positivity) p
     ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1))
   rcases(((gH.mp g).2 ε G).and (eV (max 1 U))).exists with⟨M,hp,p⟩
   refine⟨M,le_of_max_le_left p,iF (le_of_max_le_right p)
     (iF (Nat.le_succ M) (l3 (by omega:1<3)).le),
    by simpa only[Nat.cast_pow,kH] using hp.le⟩
  let L:ℕ:=3^(M+1);have hI:0<L:=by positivity
  refine⟨L,hZ,?_⟩
  have m9:o 0=.level 0:=by simp[o,dw]
  have no:o (L:ℤ)=.level 0:=by
   have g:(2*L+1) % 3≠0:=(by have:3∣L:=⟨3^M,by dsimp[L];rw[hW]⟩;omega)
   simp only[o,show(2*(L:ℤ)+1).natAbs=2*L+1 by omega,dx g]
  let w:{w:e7 e5//w.length=L}:=⟨au o 0 L,av _ 0 L⟩
  have R:ofReal (exp ((L:ℝ)*(B-ε)))≤ d7 d0 φ (.level 0) L:=by
   refine iF ?_ (jx w)
   have hN:dX w.1 o 0:=aw o 0 L;have hP:w.1.length=L:=w.2
   refine gT o h5 (il hN (gT m9 (by simpa only[hP] using no) (eM (f8.mpr ?_))))
   let V:ℕ→ℝ:=fun r=>if r=0 then A else -((r+1:ℕ):ℝ)
   have hK:∀ r,φ (fun _=>.level r)=V r:=fun r=>by
    cases r with
    | zero=>simp only[φ,cascadePotential,V,↓reduceIte]
    | succ _=>
      simp only[φ,cascadePotential,V,gb,↓reduceIte,
      Nat.cast_add,iR];ring
   let k0:ℕ:=(L-1)/2
   have mS:L % 2=1:=(by dsimp only[L];induction (M+1) with|zero=>rfl|succ r ih=>rw[hW];omega)
   have c1:k0<L∧2*k0+1=L:=⟨by omega,by omega⟩
   have m6:∑ k∈dI L,V (dw (2*k+1))=∑ u∈dI L,V (if u=0 then M else dw u)+ (V (dw L)-V M):=by
    let f:ℕ→ℕ:=fun k=>(2*k+1) % L
    have W:Set.InjOn f ↑(dI L):=fun g O p h2 he=>by
     have:=eN.mp O;have:=eN.mp h2
     have G:∀{a b:ℕ},a≤b→a % L=b % L→L∣b-a:=fun {a b} hab hm=>
      ⟨b/L-a/L,by
       have d1:=l1 a L;have d2:=l1 b L
       rw[Nat.mul_sub_left_distrib];omega⟩
     have ew:L∣(2*max g p-2*min g p):=by
      rcases le_total g p with h|h
      · simp only[max_eq_right h,lj h]
        simpa only[show(2*p+1)-(2*g+1)=2*p-2*g by omega] using G (by omega) he
      · simp only[max_eq_left h,kt h]
        simpa only[show(2*g+1)-(2*p+1)=2*g-2*p by omega] using G (by omega) he.symm
     have m5:Nat.Coprime L 2:=(by rw[Nat.coprime_two_right];exact Nat.odd_iff.mpr mS)
     have:2*max g p-2*min g p=2*(max g p-min g p):=by omega
     rw[this,kg] at ew;have nk:L∣(max g p-min g p):=m5.dvd_of_dvd_mul_right ew
     have hp:max g p-min g p<L:=by omega
     have hz:=Nat.eq_zero_of_dvd_of_lt nk hp;omega
    have hE:(dI L).image f=dI L:=eq_of_subset_of_card_le
     (fun u hu=>eN.mpr (by
      rcases ff.mp hu with⟨k,_,rfl⟩;exact mC _ hI))
     (by rw[card_image_of_injOn W])
    have ho:∀ k∈dI L,k≠k0 →
      dw (2*k+1)=dw (f k):=fun k hk gn=>by
     have hkL:=eN.mp hk;by_cases hp:k<k0
     · dsimp only[f];rw[kL (by omega)]
     · have nb:k0<k:=by omega
       have hfk:f k=2*k+1-L:=by
        dsimp only[f]
        have:2*k+1=(2*k+1-L)+1*L:=by omega
        conv_lhs=>rw[this]
        rw[jR,kL (by omega)]
       have hD:f k<L:=mC _ hI;have G:0<f k:=by omega
       have hB:¬(L∣f k):=fun hd=> G.ne' (Nat.eq_zero_of_dvd_of_lt hd hD);have m7:dw (f k)<M+1:=by
        by_contra hf
        have O:∀ t n,t≤dw n→0<n→3^t∣n:=by
         intro t;induction t with
         | zero=>intro _ _ _;exact one_dvd _
         | succ t ih=>
          intro n ht hn;obtain⟨m,rfl⟩:∃ m,n=m+1:=⟨n-1,by omega⟩
          rw[dw] at ht;split_ifs at ht with hm3
          · have hd:=ih ((m+1)/3) (by omega) (by omega);rw[hW];rcases hd with⟨q,hq⟩
            have m4:3*((m+1)/3)=m+1:= Nat.mul_div_cancel' (ks hm3);exact⟨q,by rw[←m4,hq,gY]⟩
          · omega
        exact hB (O (M+1) (f k) (by omega) G)
       have m1:2*k+1=f k+L:=by omega
       rw[m1]
       suffices ∀(r a b:ℕ),0<a→dw a=r→3^(r+1)∣b →
         dw (a+b)=r from
        this (dw (f k)) (f k) L G rfl (Nat.pow_dvd_pow 3 (by omega:dw (f k)+1≤M+1))
       intro r;induction r with
       | zero=>
        intro a b ha X h3
        have mV:a % 3≠0:=fun hm=>by
         have:=dz ha (r:=1) (by simpa using ks hm)
         omega
        have nl:3∣b:=by simpa using h3
        exact dx (by
       rcases nl with⟨q,rfl⟩;omega)
       | succ r ih=>
        intro a b ha h4 h3;have nd:3∣a:=by
         obtain⟨m,rfl⟩:∃ m,a=m+1:=⟨a-1,by omega⟩;rw[dw] at h4;split_ifs at h4 with hm
         exact ks hm
        rcases nd with⟨a',rfl⟩;rw[hW] at h3;rcases h3 with⟨b',m2⟩;rw[gY] at m2;subst m2
        have hS:0<a':=by omega
        rw[dy hS] at h4
        rw[←mul_add,dy (by omega),ih a' (3^(r+1)*b') hS (by omega) (dvd_mul_right _ _)];omega
    have G:∑ u∈dI L,V (if u=0 then M else dw u)=∑ k∈dI L,V (if f k=0 then M else dw (f k)):=by
     conv_lhs=>rw[←hE,ja W]
    rw[G];have hR:f k0=0:=by dsimp[f];rw[c1.2,Nat.mod_self]
    have C:∑ k∈dI L,(V (dw (2*k+1))- V (if f k=0 then M else dw (f k)))=V (dw L)-V M:=by
     rw[sum_eq_single k0 (fun k hk gn=>by
      have mY:f k≠0:=fun X=>gn (W hk (eN.mpr c1.1) (X.trans hR.symm))
      rw[eX mY,ho k hk gn,jq])
      (fun h=>absurd (eN.mpr c1.1) h),hR,fp rfl,c1.2]
    rw[iu] at C;linarith only[C]
   have G:dw L=M+1:=by
    dsimp only[L];clear * -;induction (M+1) with
    | zero=>exact dx (by omega)
    | succ r ih=>rw[hW,dy (by positivity),ih];omega
   have p:V (dw L)-V M=-1:=(by rw[G];simp only[V,gb,show M≠0 by omega,↓reduceIte];push_cast;ring)
   have h6:dH φ L o=∑ k∈dI L,V (dw (2*k+1)):=by
    dsimp only[dH,birkhoffSum];refine eS rfl fun k _=>?_
    have mV:(2*(k:ℤ)+1).natAbs=2*k+1:=by omega
    have hl:φ (dP^[k] o)=φ (fun _=>(dP^[k] o) 0):=rfl;rw[hl,aa,eP];dsimp only[o];rw[mV];exact hK _
   have c2:=dA A M hU;have g:(1:ℝ)≤(L:ℝ)*ε:=by
    have O:=(gQ (gB.mpr hI:(0:ℝ)<(L:ℝ))).mp mT
    have h2:(1:ℝ)≤((M+1:ℕ):ℝ):=by exact_mod_cast (by omega:1≤M+1)
    linarith only[O,h2]
   dsimp only[dH] at h6;rw[h6,m6,p];dsimp only[L,B] at c2 ⊢
   linarith only[c2,g,show((3^(M+1):ℕ):ℝ)*((2/3*A-5/6)-ε)=
    ((3^(M+1):ℕ):ℝ)*(2/3*A-5/6)-((3^(M+1):ℕ):ℝ)*ε by ring]
  rcases J with⟨s,I,hs⟩;have K:d7 d0 φ (.level 0) L≠⊤:= fR fz ((aP _ φ _ L).trans (aW _ I hs L))
  have hj:d7 d0 φ (.level 0) L≠0:=(eO (io.mpr (eE _)) R).ne'
  simp only[erealLogDiv,hj,K,↓reduceIte,fI,g9 (gB.mpr hI:(0:ℝ)<(L:ℝ))];have gw:=ga K R
  rw[fk (eE _).le] at gw;have hg:=ie (eE _) gw
  rw[gp] at hg;linarith only[hg,show(B+-ε)*(L:ℝ)=(L:ℝ)*(B-ε) by ring]
 have fs:∀ F:ℕ→e7 e5,ei d0 F → (B:fW)≤(⨅ n:ℕ,dN (dM F n) φ)∧ (⨅ n:ℕ,dT (dM F n) φ)=ej d0 φ:=by
  intro F hF;refine⟨le_iInf fun n=>?_,(mN hF D fv).2.1⟩
  let M:ℕ:=max 1 ((dI n).sup fun i=>dl (F i));have hU:1≤M:=fm _ _;let P:ℕ:=3^(M+1)
  have mP:0<P:=by positivity
  let p:ℤ→e5:=fun j=>
   let r:=(j % (P:ℤ)).toNat
   .level (if r=0 then M else dw r)
  have np:p∈dM F n:=fun i hi ⟨e0,hr⟩=>by
   have mZ:∃ x∈d0,dX (F i) x e0:=by
    by_cases g1:CascadeSym.level M∈F i
    · have:M<M:=kr (dm g1) ((fG (f:=fun i=>dl (F i)) (eN.mpr hi)).trans (fg _ _))
      omega
    · exfalso
      let z:ℤ→e5:=fun j=>
       .level (if(j % (P:ℤ)).toNat=0 then M+dw (2*(j/(P:ℤ))+1).natAbs+1 else dw (j % (P:ℤ)).toNat)
      have it:z∈d0:=by
       intro j m h9;refine⟨di _ _ _,Or.inl ?_⟩
       by_cases hmM:m<M
       · let Q:ℕ:=3^(m+2);have hy:Q∣P:=Nat.pow_dvd_pow 3 (by omega)
         have e2:(0:ℤ)<(Q:ℤ):=by positivity
         let r:=(j % (Q:ℤ)).toNat;let d:ℕ:=if r=0 then Q else r
         have hrQ:r<Q:=by have:=fV j e2;have:=fi j e2.ne';omega
         have bq:1≤d∧d≤Q:=by dsimp[d];split_ifs<;>omega
         have o:(Q:ℤ)∣(j-(d:ℤ)):=by
          rw[kW];have g:(r:ℤ)=j % (Q:ℤ):=gj (fi j e2.ne');dsimp[d];split_ifs with X
          · rw[iT,←g,X];simp
          · rw[g,iT,lQ,jq,kV]
         let k:=Q-d;have G:∃ s≥m+1,z (j-(d:ℤ))=.level s:=by
          dsimp only[z];by_cases X:((j-(d:ℤ)) % (P:ℤ)).toNat=0
          · exact⟨M+dw (2*((j-(d:ℤ))/(P:ℤ))+1).natAbs+1,by omega,by rw[fp X]⟩
          · refine⟨_,?_,by rw[eX X]⟩
            have g:Q∣((j-(d:ℤ)) % (P:ℤ)).toNat:=by
             have O:(Q:ℤ)∣(j-(d:ℤ)) % (P:ℤ):=by
              have R:(Q:ℤ)∣(P:ℤ):=kd.mpr hy;have W:=jU (j-(d:ℤ)) (P:ℤ)
              have:=dvd_sub o (ma R ((j-(d:ℤ))/(P:ℤ)))
              rwa[show j-(d:ℤ)-(P:ℤ)*((j-(d:ℤ))/(P:ℤ))=
               (j-(d:ℤ)) % (P:ℤ) by linarith only[W]] at this
             exact kd.mp (by
              rwa[gj (fi _ (by positivity))])
            have:=dz (jg X) g;omega
         rcases G with⟨s,hs,g⟩;refine⟨s,hs,?_⟩
         have cw:(dh z j m)[k]'(by simp[dh];dsimp[Q] at bq k;omega)=.level s:=by
          rw[dj _ _ _ k (by dsimp[Q] at bq k;omega)];rw[←g];congr 1;dsimp[k,Q] at bq ⊢;omega
         exact cw▸f4 _
       · by_cases R:j % (P:ℤ)=0
         · let g:ℤ:=j/(P:ℤ);let S:ℕ:=3^(m-M+1);have mO:(0:ℤ)<(S:ℤ):=by positivity
           have nc:S % 2=1:=by
            dsimp[S];induction (m-M+1) with
            | zero=>rfl
            | succ r ih=>rw[hW];omega
           let G:ℤ:=((S+1)/2:ℕ);let rq:ℕ:=(((2*g+1)*G) % (S:ℤ)).toNat;have nr:rq<S:=by
            have:=fV ((2*g+1)*G) mO
            have:=fi ((2*g+1)*G) mO.ne';omega
           let W:ℕ:=if rq=0 then S else rq;have m8:1≤W∧W≤S:=by dsimp[W];split_ifs<;>omega
           let d:ℕ:=W*P;have hV:1≤d∧d≤3^(m+2):=by
            refine⟨Nat.mul_pos (by omega) mP,?_⟩
            calc
             W*P≤S*P:=gm P m8.2
             _ = 3^(m+2):=by dsimp[S,P];rw[←pow_add];congr 1;omega
           have o:(j-(d:ℤ)) % (P:ℤ)=0:=(by dsimp[d];rw[iT,R,Int.mul_emod_left,jq,kV])
           have g2:(j-(d:ℤ))/(P:ℤ)=g-(W:ℤ):=by
            have O:j=(P:ℤ)*g:=(by have:=jU j (P:ℤ);rw[R,gq] at this;exact this.symm)
            rw[show j-(d:ℤ)=(g-(W:ℤ))*(P:ℤ) by rw[O];dsimp[d];ring,
             Int.mul_ediv_cancel _ (by positivity)]
           have mQ:(S:ℤ)∣2*(g-(W:ℤ))+1:=by
            have O:(S:ℤ)∣((2*g+1)*G-(W:ℤ)):=by
             have m3:(rq:ℤ)=((2*g+1)*G) % (S:ℤ):= gj (fi _ mO.ne');rw[kW];dsimp[W];split_ifs with X
             · rw[iT,←m3,X];simp
             · rw[m3,iT,lQ,jq,kV]
            have C:=dvd_sub (dvd_mul_of_dvd_right O 2)
             (ma (⟨1,by dsimp[G];omega⟩:(S:ℤ)∣2*G-1) (2*g+1))
            rwa[show 2*((2*g+1)*G-(W:ℤ))-(2*G-1)*(2*g+1)= 2*(g-(W:ℤ))+1 by ring] at C
           have na:m-M+1≤dw (2*(g-(W:ℤ))+1).natAbs:=
            dz (Int.natAbs_pos.mpr (by omega)) (kd.mp (by simpa only[Int.dvd_natAbs] using mQ))
           let s':=M+dw (2*(g-(W:ℤ))+1).natAbs+1;refine⟨s',by omega,?_⟩
           let k:=3^(m+2)-d;have cw:(dh z j m)[k]'(by simp[dh];omega)=.level s':=by
            rw[dj _ _ _ k (by omega),show j-((3^(m+2)-k:ℕ):ℤ)=j-(d:ℤ) by omega]
            dsimp only[z];rw[o,Int.toNat_zero,fp rfl,g2]
           exact cw▸f4 _
         · have W:=fi j (by positivity:(P:ℤ)≠0);have hp:=fV j (by positivity:(0:ℤ)<P)
           let d:ℕ:=(j % (P:ℤ)).toNat;have g:d≠0:=by omega
           have G:d<P:=by omega
           dsimp only[z] at h9;rw[eX g] at h9;injection h9 with hm;have nj:m≤M:=by
            by_contra nb
            have O:∀ t n,t≤dw n→0<n→3^t∣n:=by
             intro t;induction t with
             | zero=>intro _ _ _;exact one_dvd _
             | succ t ih=>
              intro n ht hn;obtain⟨u,rfl⟩:∃ u,n=u+1:=⟨n-1,by omega⟩
              rw[dw] at ht;split_ifs at ht with hu
              · rcases ih ((u+1)/3) (by omega) (by omega) with⟨c,hc⟩
                have ng:u+1=3*((u+1)/3):=by omega
                rw[hW,ng,hc,←gY];exact dvd_mul_right _ c
              · omega
            change dw d=m at hm;have nq:3^(M+1)≤d:=Nat.le_of_dvd (jg g) (O (M+1) d (by omega) (jg
             g));change d<3^(M+1) at G;omega
           have nm:d≤3^(m+2):= G.le.trans (g5 (by omega) (by omega));have o:(j-(d:ℤ)) % (P:ℤ)=0:=by
            rw[iT,show(d:ℤ)=j % (P:ℤ) from gj W,lQ,jq,kV]
           let s':=M+dw (2*((j-(d:ℤ))/(P:ℤ))+1).natAbs+1;refine⟨s',by omega,?_⟩
           let k:=3^(m+2)-d;have cw:(dh z j m)[k]'(by simp[dh];omega)=.level s':=by
            rw[dj _ _ _ k (by omega),show j-((3^(m+2)-k:ℕ):ℤ)=j-(d:ℤ) by omega]
            dsimp only[z];rw[o,Int.toNat_zero,fp rfl]
           exact cw▸f4 _
      exact(hF.2 z).mp it i ⟨e0,fun g=>by
       have hx:=hr g;dsimp only[z,p] at hx ⊢;by_cases X:((e0+(g.1:ℤ)) % (P:ℤ)).toNat=0
       · rw[fp X] at hx;exact absurd (hx▸j0 (F i) g) g1
       · rwa[eX X] at hx ⊢⟩
   rcases mZ with⟨x,hx,g⟩;exact(hF.2 x).mp hx i ⟨e0,g⟩
  have g:dP^[P] p=p:=funext fun j=>by
   simp only[p,aa,lc]
  have o:(P:ℝ)*B≤dH φ P p:=by
   let V:ℕ→ℝ:=fun r=>if r=0 then A else -((r+1:ℕ):ℝ)
   have h6:dH φ P p =∑ k∈dI P,V (if k=0 then M else dw k):=by
    dsimp only[dH,birkhoffSum];refine eS rfl fun k hk=>?_
    have R:=eN.mp hk;have G:((k:ℤ) % (P:ℤ)).toNat=k:=(by rw[fT (by omega) (by omega),gc])
    have O:(dP^[k] p) 0=.level (if k=0 then M else dw k):=(by simp only[aa,eP,p,G])
    dsimp only[φ,d9,cascadePotential,V];rw[O];cases (if k=0 then M else dw k)<;>rfl
   rw[h6];exact dA A M hU
  refine iF ?_ (k4 (d4 (dM F n) φ) (.level M))
  refine gC ?_
  rw[jr];intro U;let Q:=max 1 U;have hy:0<Q*P:=Nat.mul_pos (by omega) mP
  refine⟨Q*P,by nlinarith[mP,show U≤Q from fg 1 U],?_⟩
  have G:dP^[Q*P] p=p:=by
   have O:∀ q,dP^[q*P] p=p:=fun q=>by
    induction q with
    | zero=>simp
    | succ r fL=>rw[lu,i5,g,fL]
   exact O Q
  have O:((Q*P:ℕ):ℝ)*B≤dH φ (Q*P) p:=by
   have:dH φ (Q*P) p=(Q:ℝ)*dH φ P p:=by
    clear * - g;induction Q with
    | zero=>simp[birkhoffSum]
    | succ q ih=>
     rw[lu,a8,ih,show dP^[q*P] p=p from by
       clear ih;induction q with
       | zero=>simp
       | succ r fL=>rw[lu,i5,g,fL]]
     push_cast;ring
   rw[this];push_cast
   have:=eI o (eU Q)
   linarith only[this,show(Q:ℝ)*((P:ℝ)*B)=(Q:ℝ)*(P:ℝ)*B by ring]
  let R:{x:ℤ→e5//x∈dM F n∧dP^[Q*P] x=x∧x 0=.level M}:=⟨p,np,G,by simp[p]⟩
  have hf:ofReal (exp (((Q*P:ℕ):ℝ)*B))≤
    dR (dM F n) φ (.level M) (Q*P):=
   (eM (f8.mpr O)).trans (jx R)
  rcases J with⟨s,I,hs⟩
  have K:dR (dM F n) φ (.level M) (Q*P)≠⊤:= fR fz ((bh _ φ _ hy).trans (aW _ I hs _))
  have hj:dR (dM F n) φ (.level M) (Q*P)≠0:=(eO (io.mpr (eE _)) hf).ne'
  simp only[erealLogDiv,hj,K,↓reduceIte,fI,g9 (gB.mpr hy:(0:ℝ)<((Q*P:ℕ):ℝ))];have gw:=ga K hf
  rw[fk (eE _).le] at gw;have hg:=ie (eE _) gw;rw[gp] at hg;linarith only[hg]
 have e1:=mN dn D fv;have Y:eb d0 φ≤ej d0 φ:=(aR _ φ).trans e1.2.2.1.le
 have m0:⊥<ej d0 φ:= eO (jN B) (aq.trans Y)
 exact⟨mR,hH,fv,nh,J,D,dD A,fu,fn,hv,aq,Y,e1.2.2.1,e1.2.2.2.1,fs,e1.2.2.2.2 m0⟩
/-- Arbitrarily large finite upper-lower pressure gaps under uniform one-symbol exponential
summability on `cascadeShift`: for every target gap `G > 0`, choosing `A` large gives a one-symbol
locally constant, bounded-above, locally Hölder, strongly one-symbol summable potential whose upper
Gurevich pressure limit is finite and exceeds the lower topological pressure limit by more than
`G` across all valid presentations. -/
theorem cascadeShift_arbitrarily_large_summable_gap [TopologicalSpace CascadeSym]
    [DiscreteTopology CascadeSym] [MeasurableSpace CascadeSym]
    [MeasurableSingletonClass CascadeSym] (G : ℝ) :
    ∃ A ≥ (2 : ℝ),
      (∀ (F : ℕ → List CascadeSym) (T : ℕ → List CascadeSym × CascadeSym)
        (N : CascadeSym → ℕ),
        IsForbiddenPresentation cascadeShift F →
        IsTransitionPresentation cascadeShift T N →
          (⨆ n : ℕ, topPressure (lowerShift T n) (cascadePotential A)) ≤
              ((Real.log (5 / 2) : ℝ) : EReal) ∧
            ((Real.log (5 / 2) + max 0 G + 1 : ℝ) : EReal) ≤
              (⨅ n : ℕ, gurevichPressure (upperShift F n) (cascadePotential A))) ∧
      (∀ n : ℕ, gurevichPressure (upperShift cascadeForbidden n) (cascadePotential A) < ⊤) := by
 let A:ℝ:=max 2 ((3/2)*(log (5/2)+max 0 G+1+5/6));have b:(2:ℝ)≤A:=fm _ _
 have c:=cascadeShift_oneSymbol_summable_disproof (A:=A) (by linarith only[b])
 refine⟨A,b,fun F T N d e=>⟨?_,?_⟩,c.2.2.2.2.2.2.2.1⟩
 · simpa only[b,↓reduceIte] using(c.2.2.2.2.2.2.2.2.1 T N e).1
 · refine iF (fI.mpr ?_) (c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 F d).1
   have:(3/2)*(log (5/2)+max 0 G+1+5/6)≤A:=fg _ _
   linarith only[this]
private lemma dE (B : ℕ → ℝ) (M : ℕ) (hM : 1 ≤ M) :
    let c : ℕ → ℝ := fun a => exp (B a)
    ∃! r : ℝ, c 0 < r ∧
      c 0 / r + ∑ m ∈ dI M, c 0 ^ (m + 1) * c (m + 1) / r ^ (m + 2) = 1 := by
 intro c;have e:0<c 0:=eE _;let f:ℝ→ℝ:=fun r=>c 0/r+∑ m∈dI M,c 0^(m+1)*c (m+1)/r^(m+2)
 have d:StrictAntiOn f (Set.Ioi 0):=fun x l y hy p=>
  add_lt_add_of_lt_of_le (i8 e l p) (e4 fun m _=>gN (by positivity) (i1 l _) (hG l.le p.le _))
 have h:1<f (c 0):=by
  dsimp only[f];rw[mA e.ne']
  have k:0<∑ m∈dI M,c 0^(m+1)*c (m+1)/c 0^(m+2):=
   k5 (fun m _=>by dsimp[c];positivity) (nonempty_range_iff.mpr (by omega))
  linarith only[k]
 let R:ℝ:=c 0+1+∑ m∈dI M,c (m+1);have j:c 0<R:=by
  have:0≤∑ m∈dI M,c (m+1):=fK fun _ _=>(eE _).le
  dsimp[R];linarith
 have b:0<R:=je e j;have s:f R<1:=by
  dsimp only[f]
  have k:∀ m∈dI M,c 0^(m+1)*c (m+1)/R^(m+2)≤c (m+1)/R:=
   fun m _=>by
    rw[gz R (m+1),←div_mul_div_comm];refine jf (gx (eE _).le b.le) ?_
    rw[←div_pow];exact kX (gx e.le b.le) ((div_le_one b).mpr j.le)
  refine gE (gU (e4 k) _) ?_
  rw[←lz,←k2,div_lt_one b];dsimp[R];linarith
 have g:ContinuousOn f (Set.Icc (c 0) R):=
  (iG.div continuousOn_id fun x l=>(eO e l.1).ne').add
   (continuousOn_finsetSum _ fun m _=>iG.div (continuousOn_pow _)
    fun x l=>pow_ne_zero _ (eO e l.1).ne')
 obtain⟨r,v,o⟩:∃ r∈Set.Icc (c 0) R,f r=1:= intermediate_value_Icc' j.le g ⟨s.le,h.le⟩
 have n:c 0 < r:=ir v.1 fun z=>by
  rw[←z] at o;linarith only[o,h]
 refine⟨r,⟨n,o⟩,fun y ⟨q,A⟩=>?_⟩
 rcases lt_trichotomy y r with t|w|u
 · have:=d (je e q) (je e n) t;linarith
 · exact w
 · have:=d (je e n) (je e q) u;linarith
private lemma dF {ψ : ℕ → ℝ} (R : Summable (fun a : ℕ => exp (ψ a))) : ∃ p : ℝ, ψ 0 < p ∧
 (∑' m : ℕ, exp (((m + 1 : ℕ) : ℝ) * ψ 0 + ψ (m + 1) - ((m + 2 : ℕ) : ℝ) * p)) = 1 - exp (ψ 0 - p) ∧
 (∀ (T : ℕ → e7 ℕ × ℕ) (N : ℕ → ℕ), ea dK T N → Tendsto (fun n : ℕ => dT (dQ T n) (dS ψ)) gf
 (nhds (p : fW)) ∧ Tendsto (fun n : ℕ => dN (dQ T n) (dS ψ)) gf (nhds (p : fW)) ∧
 (⨆ n : ℕ, dT (dQ T n) (dS ψ)) = (p : fW)) ∧ dN dK (dS ψ) = (p : fW) ∧ eb dK (dS ψ) = (p : fW) ∧
 dT dK (dS ψ) = (p : fW) ∧ Tendsto (fun n : ℕ => dN (dM dO n) (dS ψ)) gf (nhds (p : fW)) ∧
 Tendsto (fun n : ℕ => dT (dM dO n) (dS ψ)) gf (nhds (p : fW)) ∧ (⨅ n : ℕ, dN (dM dO n) (dS ψ)) =
 (p : fW) := by
 classical
 let O:=dS ψ;let c:ℕ→ℝ:=fun a=>exp (ψ a);have y:∀ a,0<c a:=fun _=>eE _;let C:ℝ:=∑' a:ℕ,c a
 have hv:0<C:=(cy R).1;let g:ℕ→ℝ:=fun M=> fH (dE ψ (M+1) (iS M))
 have o:=fun M=> (fS (dE ψ (M+1) (iS M))).1
 have hc:mv g:=fun hf e0 h12=>by
  by_contra hE;have B:g e0<g hf:=lB hE;have h1:=(o hf).2;have h2:=(o e0).2
  have l:0<g e0:=je (y 0) (o e0).1;have E:c 0/g hf<c 0/g e0:=i8 (y 0) l B
  have J:∑ m∈dI (hf+1),c 0^(m+1)*c (m+1)/(g hf)^(m+2)≤
    ∑ m∈dI (e0+1),c 0^(m+1)*c (m+1)/(g e0)^(m+2):=
   (e4 fun m _=>gN (by positivity) (i1 l _) (hG l.le B.le _)).trans
    (eQ (range_mono (by omega)) fun _ _ _=>by positivity)
  linarith only[h1,h2,E,J]
 have mP:∀ M,g M≤C:=fun M=>by
  by_contra hE;have B:C<g M:=lB hE;have l:0<g M:=je (y 0) (o M).1
  have J:∀ m∈dI (M+1),
    c 0^(m+1)*c (m+1)/(g M)^(m+2)≤c (m+1)/g M:=fun m _=>by
   rw[gz (g M) (m+1),←div_mul_div_comm];refine jf (gx (y _).le l.le) ?_
   rw[←div_pow];exact kX (gx (y 0).le l.le) ((div_le_one l).mpr (o M).1.le)
  have h1:1≤(c 0+∑ m∈dI (M+1),c (m+1))/g M:=(by rw[k2,lz];linarith only[(o M).2,e4 J])
  have h2:c 0+∑ m∈dI (M+1),c (m+1)≤C:=by
   have P:c 0+∑ m∈dI (M+1),c (m+1)=∑ a∈dI (M+2),c a:=by
    rw[show M+2=(M+1)+1 by omega,k6 c (M+1),add_comm]
   rw[P];exact R.sum_le_tsum _ fun _ _=>(y _).le
  have:=(one_le_div l).mp h1;linarith only[this,h2,B]
 let z:ℝ:=⨆ M:ℕ,g M;have U:BddAbove (Set.range g):=⟨C,by rintro _ ⟨M,rfl⟩;exact mP M⟩
 have W:Tendsto g gf (nhds z):=tendsto_atTop_ciSup hc U;have X:c 0<z:=eO (o 0).1 (le_ciSup U 0)
 have A:0<z:=je (y 0) X;let p:ℝ:=log z
 have m1:ψ 0<p:=(by dsimp[p];rw[←gp (ψ 0)];exact Real.log_lt_log (y 0) X)
 have g1:∀ r:ℝ,0 < r→∀ m:ℕ,
   c 0^(m+1)*c (m+1)/r^(m+2)=exp (((m+1:ℕ):ℝ)*ψ 0+ψ (m+1)-((m+2:ℕ):ℝ)*log r):=
  fun r J m=>by
   dsimp only[c];rw[Real.exp_sub,fN,fZ,fZ,iz J]
 have V:∀ r≥z,
   Summable (fun m:ℕ=>c 0^(m+1)*c (m+1)/r^(m+2)):=fun r J=>by
  have l:0 < r:=eO A J;have B:Summable (fun m:ℕ=>c (m+1)/r):=(((fU 1).mpr R).div_const r)
  refine iP (fun _=>by positivity) (fun m=>?_) B
  rw[gz r (m+1),←div_mul_div_comm];refine jf (gx (y _).le l.le) ?_
  rw[←div_pow];exact kX (gx (y 0).le l.le) ((div_le_one l).mpr (eO X J).le)
 have e3:(∑' m:ℕ,c 0^(m+1)*c (m+1)/z^(m+2))=1-c 0/z:=by
  refine fB ?_ ?_
  · refine(V z f7).tsum_le_of_sum_range_le fun K=>?_
    cases K with
    | zero=>simp only[range_zero,sum_empty,sub_nonneg];exact(div_le_one A).mpr X.le
    | succ M=>
     have B:g M≤z:=le_ciSup U M;have P:0<g M:=je (y 0) (o M).1
     have h1:∑ m∈dI (M+1),c 0^(m+1)*c (m+1)/z^(m+2)≤ 1-c 0/g M:=by
      have mV:=e4 (s:=dI (M+1)) fun m _=>
       gN (by positivity:0≤c 0^(m+1)*c (m+1)) (i1 P (m+2)) (hG P.le B (m+2))
      linarith only[mV,(o M).2]
     have J:Tendsto (fun k:ℕ=> (c 0/g k)+∑ m∈dI (M+1),c 0^(m+1)*c (m+1)/(g k)^(m+2)) gf
       (nhds (c 0/z+∑ m∈dI (M+1),c 0^(m+1)*c (m+1)/z^(m+2))):=
      (ft.div W A.ne').add (tendsto_finsetSum _ fun m _=>ft.div (W.pow _) (pow_ne_zero _ A.ne'))
     have mZ:∀ᶠ k in gf,
       c 0/g k+∑ m∈dI (M+1),c 0^(m+1)*c (m+1)/(g k)^(m+2)≤1:=
      (eV M).mono fun k hk=>by
       have l:0<g k:=je (y 0) (o k).1
       have:=eQ (range_mono (Nat.succ_le_succ hk)) (f:=fun m=>c 0^(m+1)*c (m+1)/(g k)^(m+2))
        fun m _ _=>gx (fy (iq (y 0).le _) (y _).le) (iq l.le _)
       linarith only[this,(o k).2]
     linarith only[le_of_tendsto J mZ]
  · refine gV fun ε hI=>?_
    let q:ℝ:=c 0/z;have hq:0<q∧q<1:=⟨gW (y 0) A,(div_lt_one A).mpr X⟩;have B:=((fU 1).mpr R).hasSum
    rw[HasSum,SummationFilter.unconditional_filter] at B
    obtain⟨M,hM⟩:∃ M:ℕ,(∑' k:ℕ,c (k+1))-ε*g 0<∑ m∈dI (M+1),c (m+1):=by
     have P:0<g 0:=je (y 0) (o 0).1;have Q:0<ε*g 0:=iL hI P
     rcases((gH.mp B).1 _ (sub_lt_self _ Q)).exists with⟨S,hS⟩
     refine⟨S.sup id,eO hS (eQ (fun m Z=>eN.mpr (i7 (fG (f:=id) Z))) fun _ _ _=>(y _).le)⟩
    have nw:∑' k:ℕ,c (M+1+(k+1))≤ε*g 0:=by
     have:=((fU 1).mpr R).sum_add_tsum_nat_add (M+1)
     simp only[show ∀ k,k+(M+1)+1=M+1+(k+1) from fun k=>by omega] at this;linarith only[hM,this]
    have nh:1-c 0/g M ≤ (∑ m∈dI (M+1),c 0^(m+1)*c (m+1)/(g M)^(m+2)):=(by linarith only[(o M).2])
    have J:Tendsto (fun k:ℕ=> c 0/g k+∑ m∈dI (M+1),c 0^(m+1)*c (m+1)/(g k)^(m+2)) gf
      (nhds (c 0/z+∑ m∈dI (M+1),c 0^(m+1)*c (m+1)/z^(m+2))):=
     (ft.div W A.ne').add (tendsto_finsetSum _ fun m _=>ft.div (W.pow _) (pow_ne_zero _ A.ne'))
    have mZ:∀ᶠ k in gf,1-ε ≤
      c 0/g k+∑ m∈dI (M+1),c 0^(m+1)*c (m+1)/(g k)^(m+2):=
     (eV (M+1)).mono fun k hk=>by
      have l:0<g k:=je (y 0) (o k).1
      have Z:∑ m∈dI (k+1),c 0^(m+1)*c (m+1)/(g k)^(m+2)=
        (∑ m∈dI (M+1),c 0^(m+1)*c (m+1)/(g k)^(m+2))+
         ∑ j∈dI (k-M),c 0^(M+1+j+1)*c (M+1+j+1)/(g k)^(M+1+j+2):=by
       conv_lhs=>rw[show k+1=(M+1)+(k-M) by omega,hJ]
      have P:∑ j∈dI (k-M),c 0^(M+1+j+1)*c (M+1+j+1)/(g k)^(M+1+j+2)≤ε:=by
       have h1:∀ j∈dI (k-M),
         c 0^(M+1+j+1)*c (M+1+j+1)/(g k)^(M+1+j+2)≤ c (M+1+(j+1))/g 0:=fun j _=>by
        rw[gz (g k) (M+1+j+1),←div_mul_div_comm];have Q:0≤c 0/g k:=gx (y 0).le l.le
        have E:c 0^(M+1+j+1)/g k^(M+1+j+1)≤1:=by
         rw[←div_pow];exact kX Q ((div_le_one l).mpr (o k).1.le)
        exact(jf (gx (y _).le l.le) E).trans (gN (y _).le (je (y 0) (o 0).1) (hc (lR k)))
       refine(e4 h1).trans ?_
       rw[←lz,gQ (je (y 0) (o 0).1)];have Q:Summable (fun j:ℕ=>c (M+1+(j+1))):=((fU (M+2)).mpr
        R).congr fun j=>fD c (by omega);exact(Q.sum_le_tsum _ fun _ _=>(y _).le).trans nw
      linarith only[(o k).2,Z,P]
    have P:=ge_of_tendsto J mZ;have l:=(V z f7).sum_le_tsum (dI (M+1)) fun _ _=>by positivity
    linarith only[P,l]
 have gn :(∑' m:ℕ,exp (((m+1:ℕ):ℝ)*ψ 0+ψ (m+1)-((m+2:ℕ):ℝ)*p))=1-exp (ψ 0-p):=by
  have m6:=fun m=>(g1 z A m).symm;simp_rw[p,m6];rw[e3,Real.exp_sub,iz A]
 have mQ:∀ x∈dK,∀ k:ℕ,
   exp (O (dP^[k] x))=exp 0*c (x (k:ℤ)):=fun _ _ _=>by
  simp[O,oneSymbolPotential,c,aa]
 have fs:∀ M:ℕ,dT (d6 (M+1)) O =
    ((log (g M):ℝ):fW)∧
   dN (d6 (M+1)) O=((log (g M):ℝ):fW):=fun M=>by
  have h:=bV y (iS M) mQ (je (y 0) (o M).1) (o M).2
  exact⟨by simpa only[eP] using h.1,by simpa only[eP] using h.2⟩
 have hP:∀ ε>(0:ℝ),∃ hy:ℕ,∀ n≥hy,dT (dM dO n) O≤((p+ε:ℝ):fW):=by
  intro ε hI;let J:ℝ:=exp (p+ε/2);let E:ℝ:=exp (p+ε)
  have cM:z<J:=(by rw[←iz A];exact kZ.mpr (by dsimp only[p];linarith only[hI]))
  have nc:J<E:=kZ.mpr (by linarith);have bq:c 0<J:=je X cM;have hF:0<J:=je A cM
  have hB:∀ M:ℕ,
    c 0/J+∑ m∈dI M,c 0^(m+1)*c (m+1)/J^(m+2)≤1:=fun M=>by
   have h1:∑ m∈dI M,c 0^(m+1)*c (m+1)/J^(m+2)≤
     ∑' m:ℕ,c 0^(m+1)*c (m+1)/z^(m+2):=
    (e4 fun m _=>gN (by positivity) (i1 A _) (hG A.le cM.le _)).trans
     ((V z f7).sum_le_tsum _ fun _ _=>by positivity)
   have h2:c 0/J≤c 0/z:=gN (y 0).le A cM.le;linarith only[h1,h2,e3]
  let B:ℝ:=1+C/(J-c 0);have mY:1≤B:=le_add_of_nonneg_right (gx hv.le (sub_pos.mpr bq).le)
  have Q:0<B:=eO fr mY
  obtain⟨M,h9⟩:∃ M:ℕ,(∑' k:ℕ,c (M+1+k))≤(E-J)/B:=by
   have l:=R.hasSum;rw[HasSum,SummationFilter.unconditional_filter] at l;have P:0<(E-J)/B:=gW
    (by linarith) Q;rcases((gH.mp l).1 (C-(E-J)/B) (by linarith)).exists with⟨S,hS⟩;let M:=S.sup id
   have mV:∑ a∈S,c a≤∑ a∈dI (M+1),c a:=
    eQ (fun a ha=>eN.mpr (i7 (fG (f:=id) ha))) fun _ _ _=>(y _).le
   have Z:=R.sum_add_tsum_nat_add (M+1);exact⟨M,by simp_rw[kl (M+1)] at Z ⊢;linarith only[hS,mV,Z]⟩
  let d2:e7 ℕ→Prop:=fun u=>
   (∀ a∈u,a≤M)∧∀ j:ℕ,j<u.length→1≤u.getD j 0 → ∀ d:ℕ,1≤d→d≤min j (u.getD j 0)→u.getD (j-d) 0=0
  have an:∀ k:ℕ,
    ∑ u∈(c3 (dI (M+1)) k).filter d2,bx c u ≤ B*J^k:=fun k=>by
   let S:=(c3 (dI (M+1)) k).filter d2;let S0:=S.filter fun u=>∀ a∈u,a=0
   let S1:=S.filter fun u=>¬ ∀ a∈u,a=0;have h0:∑ u∈S0,bx c u≤c 0^k:=by
    have hH:S0⊆{dL k 0}:=fun u hu=>by
     rcases eJ.mp hu with⟨m3,l⟩;have aq:=((c4 _ k u).mp (eJ.mp m3).1).1
     exact j7.mpr (fa (by simp[aq]) fun i h1 _=>by
      simp[l u[i] (f4 h1)])
    refine(eQ hH fun u _ _=> bA (fun a=>(y a).le) u).trans ?_
    simp[bx]
   have h1:∑ u∈S1,bx c u ≤ ∑ d∈dI k,∑ m∈dI M,c 0^d*c (m+1)*bB c M (k-1-d):=by
    let G:fw (e7 ℕ):=(dI k).biUnion fun d=>(dI M).biUnion fun m=>
     (bu M (k-1-d)).image fun v=>dL d 0++[m+1]++v
    have nl:S1⊆G:=fun u hu=>by
     rcases eJ.mp hu with⟨m3,nb⟩;rcases eJ.mp m3 with⟨nB,nq,P⟩;have aq:=((c4 _ k u).mp nB).1
     have fn:∃ d<k,u.getD d 0≠0:=by
      by_contra gw;apply nb;intro a ha;rcases gd ha with⟨d,hd,rfl⟩
      have:=not_exists.mp gw d
      simpa[eD,eG hd,aq▸hd] using this
     classical
     let d:=Nat.find fn;rcases mz fn with⟨nA,l⟩
     have it:∀ i<d,u.getD i 0=0:=fun i hi=>by
      by_contra hne;exact Nat.find_min fn hi ⟨by omega,hne⟩
     let m:=u.getD d 0-1;have nI:m<M:=by
      have Z:d<u.length:=by omega
      have na:u.getD d 0=u[d]'Z:=(by rw[eD,eG Z,eT])
      have:=nq _ (f4 Z);dsimp only[m];rw[na] at l ⊢;omega
     let v:=u.drop (d+1);have Z:u=dL d 0++[m+1]++v:=by
      refine fa (by simp[v,aq];omega) fun i ng hi2=>?_
      by_cases ny:i<d
      · rw[eF (by simp;omega),eF (by simp;omega),e6];simpa[eD,eG ng] using it i ny
      · by_cases nP:i=d
        · subst nP;rw[eF (by simp),eH (by simp)];simp only[eL,fO,ip]
          have nm:u.getD d 0=u[d]'ng:=(by simp[eG ng])
          rw[←nm];exact(Nat.sub_add_cancel (Nat.pos_of_ne_zero l)).symm
        · rw[eH (by simp;omega)];simp only[v,eK,eL,e8,g4];congr 1;omega
     have nC:v∈bu M (k-1-d):=(bw M _ v).mpr
      ⟨by simp[v,aq];omega,fun⟨j,hj⟩=>by
       simp only[eC]
       refine⟨nq _ (List.mem_of_mem_drop (f4 hj)),fun ns=>by
        have hvj:v[j]=u.getD (d+1+j) 0:=(by simp[v,eG (by simp[v] at hj;omega:d+1+j<u.length)])
        refine⟨by
         by_contra hE
         have h0:=P (d+1+j) (by simp[v] at hj;omega) (by omega) (j+1) (by omega) (by omega)
         rw[show d+1+j-(j+1)=d by omega] at h0;exact l h0,
         fun s nN hs2=>by
          have hjs:s≤j:=by
           by_contra hE
           have nd:=P (d+1+j) (by simp[v] at hj;omega) (by omega) (j+1) (by omega) (by omega)
           rw[show d+1+j-(j+1)=d by omega] at nd;exact l nd
          have h0:=P (d+1+j) (by simp[v] at hj;omega) (by omega) s nN (by omega)
          have no:d+1+j-s<u.length:=by simp[v] at hj;omega
          rw[eD,eG no,eT] at h0
          simp only[v,g4];rw[←h0];congr 1;omega⟩⟩⟩
     exact j3.mpr ⟨d,eN.mpr nA,j3.mpr ⟨m,eN.mpr nI,ff.mpr ⟨v,nC,Z.symm⟩⟩⟩
    refine(eQ nl fun u _ _=> bA (fun a=>(y a).le) u).trans ?_
    have l:∀(I:fw ℕ) (F:ℕ→fw (e7 ℕ)),∑ u∈I.biUnion F,bx c u≤∑ i∈I,∑ u∈F i,bx c u:=by
     classical
     intro I F;induction I using Finset.induction_on with
     | empty=>simp
     | insert a s ha ih=>
      rw[biUnion_insert,mr ha]
      have:∑ u∈F a∪s.biUnion F,bx c u ≤ (∑ u∈F a,bx c u)+∑ u∈s.biUnion F,bx c u:=by
       rw[←k3];linarith only[fK (s:=F a∩s.biUnion F) fun u _=> bA (fun b=>(y b).le) u]
      linarith only[this,ih]
    refine(l (dI k) _).trans (e4 (s:=dI k) fun d _=> (l (dI M) _).trans (e4 (s:=dI M) fun m _=>?_))
    rw[ja fun P _ Z _ he=>jv he]
    have m6:∀ v,bx c (dL d 0++[m+1]++v)=
      c 0^d*c (m+1)*bx c v:=fun v=>by
     rw[bz,bz];simp only[bx,ld,kT,iv,ib,iO,g8,gv]
    simp_rw[m6];rw[←gP];rfl
   have l:∑ d∈dI k,∑ m∈dI M,c 0^d*c (m+1)*bB c M (k-1-d)≤ (C/(J-c 0))*(J^k-c 0^k):=by
    have P:∀ d∈dI k,∑ m∈dI M,c 0^d*c (m+1)*bB c M (k-1-d)≤
      C*(c 0^d*J^(k-1-d)):=fun d _=>by
     have Z:=bI (fun a=>(y a).le) hF (hB M) (k-1-d)
     have nE:∑ m∈dI M,c (m+1)≤C:=
      (((fU 1).mpr R).sum_le_tsum (dI M) fun _ _=>(y _).le).trans (by
        have:=R.sum_add_tsum_nat_add 1
        simp only[mB,jl] at this;linarith[y 0])
     calc
       ∑ m∈dI M,c 0^d*c (m+1)*bB c M (k-1-d)
       =(∑ m∈dI M,c (m+1))*(c 0^d*bB c M (k-1-d)):=by
        rw[iW];exact eS rfl fun _ _=>by ring
      _ ≤ C*(c 0^d*J^(k-1-d)):=mG nE
        (eI Z (by positivity))
        (fy (by positivity) (bE (fun a=>(y a).le) _ _))
        hv.le
    have hZ:(J-c 0)*∑ d∈dI k,c 0^d*J^(k-1-d)=J^k-c 0^k:=by
     clear * -;induction k with
     | zero=>simp
     | succ r ih=>
      rw[gF];have m8:∑ d∈dI r,c 0^d*J^(r-d)=J*∑ d∈dI r,c 0^d*J^(r-1-d):=by
       rw[gP];refine eS rfl fun d hd=>?_
       have:=eN.mp hd
       rw[show r-d=(r-1-d)+1 by omega,gz];ring
      simp only[gK,fO,kf,gv,m8]
      have:=fD (J*·) ih
      simp only[gz] at this ⊢;linarith only[this]
    refine(e4 P).trans ?_
    rw[←gP,jT,g9 (by linarith only[bq])];linarith only[fD (C*·) hZ]
   rw[←sum_filter_add_sum_filter_not S (fun u=>∀ a∈u,a=0)];have Z:c 0^k≤J^k:=hG (y 0).le bq.le k
   have P:0≤(C/(J-c 0))*c 0^k:= fy (gx hv.le (sub_pos.mpr bq).le) (iq (y 0).le k)
   dsimp only[B];change(∑ u∈S0,_)+(∑ u∈S1,_)≤_
   linarith only[h0,h1,l,Z,P,show(1+C/(J-c 0))*J^k =
     J^k+C/(J-c 0)*(J^k-c 0^k)+C/(J-c 0)*c 0^k by ring]
  have hA:∀ L:ℕ,dY (b8 M) O L ≤ ofReal (B*E^L):=by
   intro L;induction L using ii with
   | h L ih=>
    let P:ic:=∑' k:ℕ,ofReal (c (M+1+k));have h7:P≤ofReal ((E-J)/B):=by
     dsimp only[P];have l:Summable (fun k:ℕ=>c (M+1+k)):=((fU (M+1)).mpr R).congr fun k=> fD c (kl
      k (M+1));rw[←gD (fun _=>(y _).le) l];exact eM h9
    let l:(k:ℕ)→fw (e7 ℕ):=fun k=> (c3 (dI (M+1)) k).filter d2
    have mR:∀ w:{w:e7 ℕ//w.length=L},
      dU (b8 M) O w.1 ≤ if ∃ x∈b8 M,dX w.1 x 0 then ofReal (bx c w.1) else 0:=fun w=>by
     by_cases fn:∃ x∈b8 M,dX w.1 x 0
     · rw[fp fn];refine fx fun x=>fx fun _=>fx fun hl=>?_
       refine eM (jD ?_)
       have hw:w.1=au x 0 w.1.length:=
        jF (av x 0 _).symm fun k h1 _=>by
         simpa[a3] using(hl ⟨k,h1⟩).symm
       dsimp only[dH,birkhoffSum,bx]
       conv_rhs=>rw[hw,au,List.map_ofFn,List.prod_ofFn]
       simp only[ju,eP];rw[ko,←Finset.prod_range (fun k=>c (x (k:ℤ)))]
       exact mF rfl fun k _=>by
        simp only[O,oneSymbolPotential,c,aa,eP]
     · rw[eX fn];dsimp only[dU,wordWeight];exact fx fun x=>fx fun hx=>fx fun Z=>(fn ⟨x,hx,Z⟩).elim
    have fL:∀ w:{w:e7 ℕ//w.length=L},
      (if ∃ x∈b8 M,dX w.1 x 0 then ofReal (bx c w.1) else 0)≤
       (if w.1∈l L then ofReal (bx c w.1) else 0)+
        ∑ k∈dI L,
         if w.1.take k∈l k∧M<w.1.getD k 0 then
          ofReal (bx c (w.1.take k))* ofReal (c (w.1.getD k 0))* dU (b8 M) O (w.1.drop (k+1))
         else 0:=fun w=>by
     by_cases fn:∃ x∈b8 M,dX w.1 x 0
     · rw[fp fn];by_cases m9:w.1∈l L
       · rw[fp m9];exact le_self_add
       · rw[eX m9];rcases fn with⟨x,hx,hl⟩
         have Z:∀ k≤L,(∀ a∈w.1.take k,a≤M)→w.1.take k∈l k:=
          fun k hk gw=>eJ.mpr
           ⟨(c4 _ k _).mpr ⟨by simp[w.2,hk],fun a ha=>eN.mpr (i7 (gw a ha))⟩,
            gw,fun j hj ns d h4 k0=>by
             have nG:j<k:=by simpa[w.2,hk] using hj
             have nz:x (j:ℤ)=(w.1.take k).getD j 0:=by
              have:=hl ⟨j,by rw[w.2];omega⟩
              simpa[eD,eG (by rw[w.2];omega:j<w.1.length),nG] using this
             have hR:∀ s,s≤j→x (s:ℤ)=(w.1.take k).getD s 0:=fun s hs=>by
              have:=hl ⟨s,by rw[w.2];omega⟩
              simpa[eD,eG (by rw[w.2];omega:s<w.1.length),show s<k by omega] using this
             have nx:x (j:ℤ)≤M:=by
              rw[nz];exact gw _ (by
               have nt:j<(w.1.take k).length:=by simp[w.2,hk];omega
               rw[eD,eG nt,eT]
               exact f4 nt)
             have mS:∀ e:ℕ,1≤e→e≤min j ((w.1.take k).getD j 0)→ (w.1.take k).getD (j-e) 0=0:=by
              intro e;induction e using ii with
              | h e nR=>
               intro nJ he2
               have nO:=hx (j:ℤ) (by omega) nx e nJ (by omega)
                fun r m7 m0=>by
                 rw[show(j:ℤ)-(r:ℤ)=((j-r:ℕ):ℤ) by omega,hR _ (by omega)]
                 exact nR r m0 m7 (by omega)
               rw[show(j:ℤ)-(e:ℤ)=((j-e:ℕ):ℤ) by omega,hR _ (by omega)] at nO
               have nj:(w.1.take k).getD (j-e) 0≤M:=gw _ (by
                have mT:j-e<(w.1.take k).length:=by simp[w.2,hk];omega
                rw[eD,eG mT,eT]
                exact f4 mT)
               omega
             exact mS d h4 k0⟩
         have fv:∃ k<L,M<w.1.getD k 0:=by
          by_contra hnb;apply m9
          have nr:w.1.take L=w.1:=lr w.2.le
          rw[←nr];exact Z L f7 fun a ha=>by
           rcases gd ha with⟨k,hk,rfl⟩
           have:=not_exists.mp hnb k
           have hh:k<w.1.length:=eO hk (w.2.symm▸List.length_take_le L w.1);have hD:k<L:=w.2▸hh
           simp only[hD,true_and,not_lt,eD,eG hh,eT] at this;simpa only[gh] using this
         classical
         let k:=Nat.find fv;rcases mz fv with⟨hD,mU⟩
         have mW:w.1.take k∈l k:=Z k hD.le fun a ha=>by
          rcases gd ha with⟨i,hi,rfl⟩;have nH:i<k:=eO hi (List.length_take_le k w.1)
          have m5:i<w.1.length:=by rw[w.2];omega
          have nf:¬(i<L∧M<w.1.getD i 0):=Nat.find_min fv nH
          simp only[gh,show i<L by omega,true_and,not_lt,eD,eG m5,eT] at nf ⊢;exact nf
         rw[eP]
         refine iF ?_ (lU (f:=fun r=> if w.1.take r∈l r∧M<w.1.getD r 0 then
           ofReal (bx c (w.1.take r))* ofReal (c (w.1.getD r 0))*
            dU (b8 M) O (w.1.drop (r+1)) else 0)
          (fun _ _=>ke) (eN.mpr hD))
         rw[fp ⟨mW,mU⟩];have m4:w.1=w.1.take k++[w.1.getD k 0]++w.1.drop (k+1):=by
          have hh:k<w.1.length:=by rwa[w.2]
          simp only[eD,eG hh,eT,←j1 hh,List.take_append_drop]
         have nF:ofReal (bx c w.1)=
           ofReal (bx c (w.1.take k))* ofReal (c (w.1.getD k 0))* ofReal (bx c (w.1.drop (k+1))):=by
          conv_lhs=>rw[m4]
          rw[bz,bz];have nM:bx c [w.1.getD k 0]=c (w.1.getD k 0):=by
           simp only[bx,iv,ib,iO,g8,gv]
          rw[nM,fl (fy (bA (fun a=>(y a).le) _) (y _).le),fl (bA (fun a=>(y a).le) _)]
         rw[nF];refine mul_le_mul_right ?_ _
         have mX:dP^[k+1] x∈b8 M:=fun j h1 h2 d h4 k0 hz=>by
          simpa only[aa,show j-(d:ℤ)+((k+1:ℕ):ℤ)=j+((k+1:ℕ):ℤ)-(d:ℤ) by omega]
           using hx (j+((k+1:ℕ):ℤ)) (by simpa only[aa] using h1) (by simpa only[aa] using h2) d h4
            (by simpa only[aa] using k0) fun r m7 m0=>by
            simpa only[aa,show j-(r:ℤ)+((k+1:ℕ):ℤ)= j+((k+1:ℕ):ℤ)-(r:ℤ) by omega] using hz r m7 m0
         have hg:dX (w.1.drop (k+1)) (dP^[k+1] x) 0:=fun i=>by
          have m5:k+1+i.1<w.1.length:=by have:=i.2;simp at this;omega
          have:=hl ⟨k+1+i.1,m5⟩
          simp only[eP,aa,eC,g4] at this ⊢;rw[←this];congr 1;omega
         refine gT (dP^[k+1] x) mX (il hg (eM (jD ?_)))
         have nD:w.1.drop (k+1)=
           au (dP^[k+1] x) 0 (w.1.drop (k+1)).length:=
          jF (av _ 0 _).symm fun i h1 _=>by
           simpa[a3] using(hg ⟨i,h1⟩).symm
         dsimp only[bx,dH,birkhoffSum]
         conv_lhs=>rw[nD,au,List.map_ofFn,List.prod_ofFn]
         simp only[ju,eP];rw[ko,←Finset.prod_range (fun i=>c ((dP^[k+1] x) (i:ℤ)))]
         exact mF rfl fun i _=>by
          simp only[O,oneSymbolPotential,c,aa,eP]
     · rw[eX fn];exact ke
    have ni:(∑' w:{w:e7 ℕ//w.length=L},if w.1∈l L then ofReal (bx c w.1) else 0)≤ ofReal (B*J^L):=by
     let Z:fw {w:e7 ℕ//w.length=L}:= cO (l L) L fun u hu=>((c4 _ L u).mp (eJ.mp hu).1).1
     rw[lm (s:=Z) fun w nK=>eX fun hw=>nK (cP.mpr hw),eS rfl fun w hw=>fp (cP.mp hw),
      ←fF fun _ _=>bA (fun a=>(y a).le) _,
      cQ]
     exact eM (an L)
    have np:∀ k∈dI L,
      (∑' w:{w:e7 ℕ//w.length=L},if w.1.take k∈l k∧M<w.1.getD k 0 then ofReal (bx c (w.1.take k))*
         ofReal (c (w.1.getD k 0))*
         dU (b8 M) O (w.1.drop (k+1)) else 0)≤
      ofReal (B*J^k*((E-J)/B)*(B*E^(L-1-k))):=by
     intro k hk;have hD:=eN.mp hk;let Z:=(l k) × ℕ × {v:e7 ℕ//v.length=L-1-k}
     let e:Z→{w:e7 ℕ//w.length=L}:=
      fun⟨u,r,v⟩=>⟨u.1++[M+1+r]++v.1,by
       have aq:=((c4 _ k u.1).mp (eJ.mp u.2).1).1
       simp[aq,v.2];omega⟩
     have hb:∀ w:{w:e7 ℕ//w.length=L},w.1.take k∈l k∧M<w.1.getD k 0 →
       ∃ tr:Z,e tr=w:=fun w ⟨mW,mU⟩=>
      ⟨⟨⟨w.1.take k,mW⟩,w.1.getD k 0-(M+1),⟨w.1.drop (k+1),by simp[w.2];omega⟩⟩,f6 (by
        have hh:k<w.1.length:=by rw[w.2];exact hD
        have na:M+1+(w.1.getD k 0-(M+1))=w.1[k]:=by
         have:w.1.getD k 0=w.1[k]:=by
          rw[eD,eG hh,eT]
         omega
        dsimp only[e];rw[na,←j1 hh,List.take_append_drop])⟩
     have hV:(∑' w:{w:e7 ℕ//w.length=L},if w.1.take k∈l k∧M<w.1.getD k 0 then
        ofReal (bx c (w.1.take k))* ofReal (c (w.1.getD k 0))* dU (b8 M) O (w.1.drop (k+1)) else 0)≤
       ∑' tr:Z,ofReal (bx c tr.1.1)* ofReal (c (M+1+tr.2.1))* dU (b8 M) O tr.2.2.1:=by
      rw[ENNReal.tsum_eq_iSup_sum];refine fx fun S=>?_
      classical
      let S':=S.filter fun w=>w.1.take k∈l k∧M<w.1.getD k 0
      let g2:{w:e7 ℕ//w.length=L}→Z:=fun w=> if h:w.1.take k∈l k∧M<w.1.getD k 0 then fH (hb w h)
       else ⟨⟨dL k 0,eJ.mpr ⟨(c4 _ k _).mpr ⟨eL,fun a ha=>by
         rw[ix ha];exact eN.mpr (iS M)⟩,
         fun a ha=>by rw[ix ha];exact lR M,
         fun j _ _ d _ _=>by
          rw[eD,List.getElem?_replicate]
          split_ifs<;>rfl⟩⟩,
        0,⟨dL (L-1-k) 0,eL⟩⟩
      have nk:Set.InjOn g2 ↑S':=fun hK h1 hU h2 he=>by
       have c1:=(eJ.mp h1).2;have c2:=(eJ.mp h2).2
       have e1:e (g2 hK)=hK:=(by dsimp only[g2];rw[me c1];exact fS (hb hK c1))
       have e2:e (g2 hU)=hU:=(by dsimp only[g2];rw[me c2];exact fS (hb hU c2));rw[←e1,←e2,he]
      rw[←lO]
      calc
        ∑ w∈S',ofReal (bx c (w.1.take k))* ofReal (c (w.1.getD k 0))* dU (b8 M) O (w.1.drop (k+1))
        =∑ tr∈S'.image g2,ofReal (bx c tr.1.1)* ofReal (c (M+1+tr.2.1))* dU (b8 M) O tr.2.2.1:=by
         rw[ja nk];refine eS rfl fun w hw=>?_
         have cw:=(eJ.mp hw).2;have ew:e (g2 w)=w:=(by dsimp only[g2];rw[me cw];exact fS (hb w cw))
         rcases htr:g2 w with⟨u,r,v⟩;rw[htr] at ew;have hL:u.1++[M+1+r]++v.1=w.1:= fD Subtype.val ew
         have aq:=((c4 _ k u.1).mp (eJ.mp u.2).1).1;have h5:w.1.take k=u.1:=by
          rw[←hL,i6,List.take_append_of_le_length (by omega),lr aq.le]
         have h8:w.1.getD k 0=M+1+r:=(by rw[←hL,eD,gX (by simp[aq]),jP (by omega),aq,fO,kc,eT])
         have h6:w.1.drop (k+1)=v.1:=by
          rw[←hL,show k+1=(u.1++[M+1+r]).length by simp[aq],List.drop_left]
         rw[h5,h8,h6]
       _ ≤ _:=kS _
     refine hV.trans ?_
     rw[kj,tsum_fintype]
     have mO:∀ u:l k,(∑' p:ℕ × {v:e7 ℕ//v.length=L-1-k},ofReal (bx c u.1)*ofReal (c (M+1+p.1))*
        dU (b8 M) O p.2.1)=
       ofReal (bx c u.1)* (P*dY (b8 M) O (L-1-k)):=fun u=>by
      simp_rw[gY,f2,kj,f2,lo];rfl
     simp_rw[mO];have h1:∑ u:l k,ofReal (bx c u.1)≤ ofReal (B*J^k):=by
      rw[Finset.univ_eq_attach,←fF fun _ _=> bA (fun a=>(y a).le) _,mq];exact eM (an k)
     have h2:dY (b8 M) O (L-1-k)≤ ofReal (B*E^(L-1-k)):=ih _ (by omega)
     have h3:(∑ u:l k,ofReal (bx c u.1)* (P*dY (b8 M) O (L-1-k)))=
       (∑ u:l k,ofReal (bx c u.1))* P*dY (b8 M) O (L-1-k):=by
      rw[←iW,gY]
     change(∑ u:l k,ofReal (bx c u.1)* (P*dY (b8 M) O (L-1-k)))≤_;rw[h3]
     refine(mx (mx h1 h7) h2).trans ?_
     rw[←fl (by positivity),←fl (fy (by positivity) (gx (by linarith) Q.le))]
    have hts:=kK ni (e4 np)
    rw[←Summable.tsum_finsetSum (fun _ _=>ENNReal.summable),←ENNReal.tsum_add] at hts
    refine((fA mR).trans ((fA fL).trans hts)).trans ?_
    · have nn:∀ k∈dI L,
        0≤B*J^k*((E-J)/B)*(B*E^(L-1-k)):=fun _ _=>
       fy (fy (by positivity) (gx (by linarith) Q.le)) (by positivity)
      rw[←fF nn,←ENNReal.ofReal_add (by positivity) (fK nn)];refine eM (jD ?_)
      have Z:∀ k∈dI L,
        B*J^k*((E-J)/B)*(B*E^(L-1-k))=B*((E-J)*(J^k*E^(L-1-k))):=fun k _=>by
       have hB0:B≠0:=Q.ne';calc _ = (B*((E-J)/B))*(J^k*(B*E^(L-1-k))):=by ring
        _ = (E-J)*(J^k*(B*E^(L-1-k))):=by rw[mul_div_cancel₀ _ hB0]
        _ = _:=by ring
      rw[eS rfl Z,←gP,←gP];have hZ:(E-J)*∑ k∈dI L,J^k*E^(L-1-k)=E^L-J^L:=by
       clear * -;induction L with
       | zero=>simp
       | succ r ih=>
        rw[gF];have m8:∑ k∈dI r,J^k*E^(r-k)=E*∑ k∈dI r,J^k*E^(r-1-k):=by
         rw[gP];refine eS rfl fun k hk=>?_
         have:=eN.mp hk
         rw[show r-k=(r-1-k)+1 by omega,gz];ring
        simp only[gK,fO,kf,gv,m8]
        have:=fD (E*·) ih
        simp only[gz] at this ⊢;linarith only[this]
      rw[hZ];ring
  let S:fw ℕ:=((dI M).product ((dI M).product (dI M))).image fun t=>jA t.1 (jA t.2.1 t.2.2)
  refine⟨S.sup (fun i=>i+1),fun n hn=>?_⟩
  have hH:dM dO n⊆b8 M:=fun x hx j hj1 hj2 d h4 k0 hz=>by
   by_contra nu
   rcases not_or.mp nu with⟨hnz,nj⟩;let l:=jA (x (j-(d:ℤ))-1) (jA (x j-1) (d-1))
   have nL:l∈S:=ff.mpr ⟨(x (j-(d:ℤ))-1,(x j-1,d-1)),lW.mpr ⟨eN.mpr (by omega),
     lW.mpr ⟨eN.mpr (by change x j-1<M;omega),eN.mpr (by change d-1<M;omega)⟩⟩,rfl⟩
   apply hx l (eO (fE _) ((fG (f:=fun i=>i+1) nL).trans hn))
   have Z:dO l =x (j-(d:ℤ))::(dL (d-1) 0++[x j]):=by
    simp[renewalForbidden,l,lj (by omega:d-1≤x j-1),show x (j-(d:ℤ))-1+1=x (j-(d:ℤ)) by omega,
     show x j-1+1=x j by omega]
   refine⟨j-(d:ℤ),fun P=>?_⟩
   simp only[eC,Z];by_cases h0:P.1=0
   · simp[h0]
   · obtain⟨u,hu⟩:∃ u,P.1=u+1:=⟨P.1-1,by omega⟩;simp only[hu,fX];by_cases nQ:u<d-1
     · rw[eF (by simp[nQ]),e6,show j-(d:ℤ)+((u+1:ℕ):ℤ)=j-((d-1-u:ℕ):ℤ) by omega]
       exact hz (d-1-u) (by omega) (by omega)
     · have nv:u=d-1:=by have:=P.2;simp[Z] at this;omega
       subst nv;rw[eH (by simp)];simp only[eL,fO,eR];exact fD x (by omega)
  refine(aJ hH O).trans ?_
  have l:=bc Q (by dsimp only[E];exact eE _) (fc hA);dsimp only[E] at l;rwa[gp] at l
 have H:(⨅ n:ℕ,dT (dM dO n) O)≤(p:fW):=
  bU fun ε hI=>by
   rcases hP ε hI with⟨hy,l⟩;exact(iInf_le _ hy).trans (l hy f7)
 have fu:Tendsto (fun M:ℕ=>((log (g M):ℝ):fW)) gf
   (nhds (p:fW)):=
  (kR.continuousAt.tendsto.comp ((lE A.ne').tendsto.comp W))
 have hC:∀(T:ℕ→e7 ℕ × ℕ) (N:ℕ→ℕ),ea dK T N →
   Tendsto (fun n:ℕ=>dT (dQ T n) O) gf (nhds (p:fW))∧
    Tendsto (fun n:ℕ=>dN (dQ T n) O) gf (nhds (p:fW))∧
    (⨆ n:ℕ,dT (dQ T n) O)=(p:fW):=fun T N P=>by
  have B:=mI O bo P
  have E:(p:fW)≤⨆ n:ℕ,dN (dQ T n) O:=
   le_of_tendsto_of_tendsto' fu ft fun M=>by
    rcases aT (Y:=d6 (M+1)) P (fun _ hx=>hx.1) (dI (M+2))
     (fun _ hx j=>eN.mpr (i7 (hx.2 j))) with⟨J,l⟩
    rw[←(fs M).2];exact(aM l O).trans (k4 (fun n=>dN (dQ T n) O) J)
  have l:(⨆ n:ℕ,dT (dQ T n) O)≤(p:fW):= B.2.1.trans (B.2.2.1.trans H)
  have J:(⨆ n:ℕ,dN (dQ T n) O)=(p:fW):= fB (B.1.trans l) E;have P:(⨆ n:ℕ,dT (dQ T n) O)=(p:fW):= fB
   l (J.symm.trans_le B.1);exact⟨P▸iY fun _ _ h=>aJ (a6 T h) O,J▸iY fun _ _ h=>aM (a6 T h) O,P⟩
 have D:=mI O bo bp
 have hN:(p:fW)≤dN dK O:=
  le_of_tendsto_of_tendsto' fu ft fun M=>by
   rw[←(fs M).2];exact aM (fun _ (h:_∈d6 (M+1))=>h.1) O
 have d1:dT dK O≤(p:fW):= D.2.2.1.trans H
 have dq:dN dK O=(p:fW):= fB (D.2.2.2.2.1.trans (D.2.2.2.2.2.1.trans d1)) hN
 have hp:eb dK O=(p:fW):= fB (D.2.2.2.2.2.1.trans d1) (dq.symm.trans_le D.2.2.2.2.1)
 have hQ:dT dK O=(p:fW):= fB d1 (hp.symm.trans_le D.2.2.2.2.2.1)
 have ht:(⨅ n:ℕ,dN (dM dO n) O)=(p:fW):=
  fB (D.2.2.2.2.2.2.2.1.trans H) (dq.symm.trans_le D.2.2.2.2.2.2.1)
 have m2:(⨅ n:ℕ,dT (dM dO n) O)=(p:fW):= fB H (ht.symm.trans_le D.2.2.2.2.2.2.2.1)
 exact⟨p,m1,gn,hC,dq,hp,hQ,ht▸jS fun _ _ h=> aM (a5 dO h) O,m2▸jS fun _ _ h=> aJ (a5 dO h) O,ht⟩
/-- Sharp one-symbol coincidence-versus-gap dichotomy on `renewalShift`: for every bounded-above
one-symbol potential `oneSymbolPotential ψ` (`ψ : ℕ → ℝ`), the presentation-independent lower
topological pressure limit equals the upper Gurevich pressure limit on `renewalShift` if and only
if `Summable (fun a => Real.exp (ψ a))`; when summability fails, the lower limit is finite (in fact
at most `max (ψ 0) M + log 2` when `ψ ≤ M`) while every upper Gurevich pressure is `⊤`. -/
theorem renewalShift_oneSymbol_coincidence_iff {ψ : ℕ → ℝ}
    (hbd : IsBoundedAbove (oneSymbolPotential ψ))
    {T : ℕ → List ℕ × ℕ} {N : ℕ → ℕ} (hT : IsTransitionPresentation renewalShift T N) :
    ((⨆ n : ℕ, topPressure (lowerShift T n) (oneSymbolPotential ψ)) =
        (⨅ n : ℕ, gurevichPressure (upperShift renewalForbidden n) (oneSymbolPotential ψ)) ↔
      Summable (fun a : ℕ => Real.exp (ψ a))) ∧
    (¬ Summable (fun a : ℕ => Real.exp (ψ a)) →
      (⨆ n : ℕ, topPressure (lowerShift T n) (oneSymbolPotential ψ)) < ⊤ ∧
        ∀ (F : ℕ → List ℕ), IsForbiddenPresentation renewalShift F → ∀ n : ℕ,
          gurevichPressure (upperShift F n) (oneSymbolPotential ψ) = ⊤) := by
 rcases hbd with⟨b,g⟩
 have e:¬ Summable (fun a:ℕ=>exp (ψ a))→
   (⨆ n:ℕ,dT (dQ T n) (dS ψ))<⊤ ∧ ∀ F:ℕ→e7 ℕ,ei dK F→∀ n:ℕ,dN (dM F n) (dS ψ)=⊤:=fun f=>by
  refine⟨?_,fun F t n=>(b1 t f n).2⟩
  have s:(⨆ n:ℕ,dT (dQ T n) (dS ψ))≤
    ((b+log 2:ℝ):fW):=fx fun n=>by
   have j:dT (dQ T n) (dS ψ)≤ dT (dQ T n) (fun _=>b):=by
    dsimp only[dT,topPressure,ed,growthRate];refine lg (fc fun L=>?_)
    have d:dY (dQ T n) (dS ψ) L ≤
      dY (dQ T n) (fun _=>b) L:=
     fA fun w=>kN fun x=>kN fun _=>kN fun _=> eM (f8.mpr (e4 fun k _=>g (dP^[k] x)))
    exact aB d L
   have d:dT (dQ T n) (fun _=>b)≤ ((b+log 2:ℝ):fW):=by
    have l:=bY (c:=b) (q:=1) fr f7 (d:=fun _=>b) (fun _ _ _=>by simp) hT
    simpa only[one_add_one_eq_two] using (k4 (fun k=>dT (dQ T k) (fun _=>b)) n).trans l.1.le
   exact j.trans d
  exact gE s (iJ _)
 refine⟨⟨fun o=>?_,fun u=>?_⟩,e⟩
 · by_contra f
   rcases e f with⟨d,j⟩;simp only[j dO bo,iInf_const] at o;exact d.ne o
 · rcases dF u with
    ⟨p,_,_,m,_,_,_,_,_,h⟩
   exact(m T N hT).2.2.trans h.symm
/-- Sharp phase transition at `s = 1` for `powerDecayPotential s` (`ψ_s(0) = 0`,
`ψ_s(m) = -s log (1 + m)`) on `renewalShift`: for every `s ∈ (0, 1]`, the lower limit is a finite
strictly positive real while every upper Gurevich pressure is `⊤` (strict gap); for every `s > 1`,
all lower, intrinsic, upper, and variational pressures coincide with the unique positive root `p`
of the Euler renewal equation `∑_{m ≥ 0} (m + 2)^(-s) exp (-(m + 2) p) = 1 - exp (-p)` in
`(0, log 2)` and possess an invariant equilibrium state on `renewalShift`. -/
theorem renewalShift_powerDecay_phase_transition {s : ℝ} (hs : 0 < s)
    {T : ℕ → List ℕ × ℕ} {N : ℕ → ℕ} (hT : IsTransitionPresentation renewalShift T N) :
    Continuous (powerDecayPotential s) ∧
      IsLocallyHolder (powerDecayPotential s) ∧
      IsBoundedAbove (powerDecayPotential s) ∧
      (s ≤ 1 →
        (⨆ n : ℕ, topPressure (lowerShift T n) (powerDecayPotential s)) < ⊤ ∧
        (∀ F : ℕ → List ℕ, IsForbiddenPresentation renewalShift F → ∀ n : ℕ,
          gurevichPressure (upperShift F n) (powerDecayPotential s) = ⊤) ∧
        (⨆ n : ℕ, topPressure (lowerShift T n) (powerDecayPotential s)) ≠
          (⨅ n : ℕ, gurevichPressure (upperShift renewalForbidden n) (powerDecayPotential s))) ∧
      (1 < s →
        IsStronglyOneSummable (powerDecayPotential s) ∧
        ∃ p ∈ Set.Ioo (0 : ℝ) (Real.log 2),
          (∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ (-s) * Real.exp (-((m + 2 : ℕ) : ℝ) * p)) =
            1 - Real.exp (-p) ∧
          (⨆ n : ℕ, topPressure (lowerShift T n) (powerDecayPotential s)) = (p : EReal) ∧
          (⨅ n : ℕ, gurevichPressure (upperShift renewalForbidden n) (powerDecayPotential s)) =
            (p : EReal) ∧
          variationalPressure renewalShift (powerDecayPotential s) = (p : EReal) ∧
          (∃ μ : Measure (ℤ → ℕ), IsEquilibriumState renewalShift (powerDecayPotential s) μ)) := by
 let c:ℕ→ℝ:=fun a=>if a=0 then 0 else -s*log (1+(a:ℝ));have b:el s=dS c:=rfl
 have L:Continuous (el s):=(by rw[b];exact continuous_of_discreteTopology.comp (i0 0))
 have Z:eB (el s):=⟨1,fr,1/2,⟨by norm_num,by norm_num⟩,fun x y z _ _=>by
   simp only[powerDecayPotential,z,jq,abs_zero];positivity⟩
 have o:∀ x:ℤ→ℕ,el s x≤0:=fun x=>by
  dsimp only[el,powerDecayPotential];split_ifs
  · exact f7
  · have:0≤log (1+(x 0:ℝ)):=Real.log_nonneg (by linarith[eU (α:=ℝ) (x 0)])
    nlinarith only[hs,this]
 have v:∀ a:ℕ,exp (c a)=(1+(a:ℝ))^(-s):=fun a=>by
  dsimp only[c];split_ifs with z
  · simp[z]
  · rw[Real.rpow_def_of_pos (by positivity),kg]
 have d:∀ r>(0:ℝ),Summable (fun a:ℕ=>exp (r*c a))↔1 < r*s:=by
  intro r hr
  have R:∀ a:ℕ,exp (r*c a)=((a+1:ℕ):ℝ)^(-(r*s)):=fun a=>by
   dsimp only[c];split_ifs with z
   · simp[z]
   · rw[Real.rpow_def_of_pos (by positivity)];congr 1;push_cast;ring
  simp_rw[R];let q:=r*s;have u:0<q:=iL hr hs
  have e:∀{k m:ℕ},1≤k→k≤m→(m:ℝ)^(-q)≤(k:ℝ)^(-q):=
   fun {k m} l g=>by
    rw[Real.rpow_neg (by positivity),Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (gB.mpr l) q)
     (Real.rpow_le_rpow (by positivity) (mw.mpr g) u.le)
  have D:∀ K:ℕ,(∑ k∈dI K,(2:ℝ)^k*((2^k:ℕ):ℝ)^(-q))=
    ∑ k∈dI K,((2:ℝ)^(1-q))^k:=fun K=>
   eS rfl fun k _=>by
    rw[Nat.cast_pow,kH,←lv 2 k,←Real.rpow_mul ln,←Real.rpow_add two_pos,
     ←lv ((2:ℝ)^(1-q)) k,←Real.rpow_mul ln]
    congr 1;ring
  constructor
  · intro I;by_contra g;have J:q≤1:=le_of_not_gt g
    have l:∀ K:ℕ,(K:ℝ)/2≤∑ a∈dI (2^K),((a+1:ℕ):ℝ)^(-q):=by
     intro K;induction K with
     | zero=>simp
     | succ K ih=>
      have E:∑ a∈dI (2^(K+1)),((a+1:ℕ):ℝ)^(-q)=
        (∑ a∈dI (2^K),((a+1:ℕ):ℝ)^(-q))+ ∑ j∈dI (2^K),((2^K+j+1:ℕ):ℝ)^(-q):=by
       rw[gz,mul_two,hJ]
      have G:(1/2:ℝ)≤∑ j∈dI (2^K),((2^K+j+1:ℕ):ℝ)^(-q):=by
       refine iF ?_ (e4 (s:=dI (2^K)) fun j M=>by
        have:=eN.mp M
        exact e (by omega) (by rw[gz,mul_two];omega:2^K+j+1≤2^(K+1)))
       simp only[f5,f9,fo,Nat.cast_pow,kH]
       rw[←lv 2 K,←lv 2 (K+1),←Real.rpow_mul ln,←Real.rpow_add two_pos,
        show(1/2:ℝ)=(2:ℝ)^(-1:ℝ) by norm_num]
       exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast;nlinarith only[J])
      rw[E,Nat.cast_succ,k2,one_div] at *;linarith only[ih,G]
    obtain⟨K,E⟩:=jk (2*(∑' a:ℕ,((a+1:ℕ):ℝ)^(-q))+2);have M:=l K
    have Q:=I.sum_le_tsum (dI (2^K)) fun _ _=>by positivity
    linarith only[M,Q,E]
  · intro J
    have U:(2:ℝ)^(1-q)<1:= Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only[J])
    have E:Summable (fun k:ℕ=>((2:ℝ)^(1-q))^k):= iX (by positivity) U
    have G:∀ K:ℕ,∑ a∈dI (2^K-1),((a+1:ℕ):ℝ)^(-q)≤
      ∑ k∈dI K,((2:ℝ)^(1-q))^k:=fun K=>by
     rw[←D K];induction K with
     | zero=>simp
     | succ K ih=>
      have l:1≤2^K:=Nat.one_le_pow K 2 (by omega)
      rw[show 2^(K+1)-1=(2^K-1)+2^K by rw[gz,mul_two];omega,hJ,gF]
      refine kK ih ((e4 fun j _=>e l (by omega)).trans_eq ?_)
      rw[f5,f9,fo,Nat.cast_pow,kH]
    refine(summable_iff_not_tendsto_nat_atTop_of_nonneg (fun _=>by positivity)).mpr fun l=>?_
    obtain⟨N,W⟩:=js.mp (l.eventually_gt_atTop (∑' k:ℕ,((2:ℝ)^(1-q))^k))
    have O:N≤2^(N+1)-1:=(by have:=l3 (n:=N+1) (by omega:1<2);omega);have M:=W (2^(N+1)-1) O
    have Q:=(G (N+1)).trans (E.sum_le_tsum _ fun _ _=>by positivity);linarith only[M,Q]
 refine⟨L,Z,⟨0,o⟩,fun w=>?_,fun w=>?_⟩
 · have u:¬ Summable (fun a:ℕ=>exp (c a)):=by
    have:=(d 1 fr);simp only[g6] at this;exact fun h=>not_lt.mpr w (this.mp h)
   dsimp only[el] at b;rw[b];have e:IsBoundedAbove (dS c):=⟨0,o⟩
   have E:=renewalShift_oneSymbol_coincidence_iff e hT
   rcases E.2 u with⟨D,G⟩;exact⟨D,G,fun J=>u (E.1.mp J)⟩
 · have H:Summable (fun a:ℕ=>exp (c a)):=by
    simpa only[g6] using(d 1 fr).mpr (by simpa only[g6] using w)
   let t:ℝ:=(1+s)/(2*s)
   have V:t∈Set.Ioo (0:ℝ) 1:=⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith only[w])⟩
   have Y:1<t*s:=(by dsimp only[t];rw[jT,mul_div_mul_right _ _ hs.ne'];linarith only[w])
   have B:ev (el s):=⟨c,t,V,fun _=>f7,(d t V.1).mpr Y⟩
   rcases dF H with
    ⟨p,R,e,O,_,_,l,_,_,J⟩
   have S:c 0=0:=fp rfl;rw[S] at R e;have A:p<log 2:=by
    by_contra hge;have g:log 2≤p:=le_of_not_gt hge
    have M:(∑' m:ℕ,exp (((m+1:ℕ):ℝ)*0+c (m+1)- ((m+2:ℕ):ℝ)*p))<1/2:=by
     have U:Summable (fun m:ℕ=>(1/2:ℝ)^(m+2)):=(fU 2).mpr (iX (by norm_num) (by norm_num))
     have D:(∑' m:ℕ,(1/2:ℝ)^(m+2))=1/2:=by
      have z:=(iX (by norm_num) (by norm_num:(1/2:ℝ)<1)).sum_add_tsum_nat_add 2;rw[j8 (by norm_num)
       (by norm_num)] at z;simp only[gF,kJ,kA,eP] at z;norm_num at z ⊢;linarith only[z]
     have G:∀ m:ℕ,exp (((m+1:ℕ):ℝ)*0+c (m+1)- ((m+2:ℕ):ℝ)*p)≤(1/2:ℝ)^(m+2):=fun m=>by
      have E:c (m+1)<0:=by
       simp only[c,gb,↓reduceIte];have u:(1:ℝ)≤((m+1:ℕ):ℝ):=by exact_mod_cast iS m
       have:0<log (1+((m+1:ℕ):ℝ)):=Real.log_pos (by linarith only[u])
       nlinarith only[hs,this]
      have u:(1/2:ℝ)^(m+2)=exp (-((m+2:ℕ):ℝ)*log 2):=by
       rw[neg_mul,mc,fZ,iz (by norm_num),one_div,inv_pow]
      rw[u];refine f8.mpr ?_
      have:=eI g (eU (m+2))
      linarith only[E,this]
     have E:exp (((0+1:ℕ):ℝ)*0+c (0+1)-((0+2:ℕ):ℝ)*p)< (1/2:ℝ)^(0+2):=by
      have W:c 1<0:=by
       simp only[c,jI,↓reduceIte,iR,one_add_one_eq_two]
       nlinarith only[hs,Real.log_pos (by norm_num:(1:ℝ)<2)]
      have u:(1/2:ℝ)^2=exp (-2*log 2):=by
       rw[neg_mul,mc,show(2:ℝ)*log 2=((2:ℕ):ℝ)*log 2 by
        norm_num,fZ,iz (by norm_num)];norm_num
      simp only[eP,kH,kx,u];exact kZ.mpr (by linarith only[W,g])
     have I:Summable (fun m:ℕ=>exp (((m+1:ℕ):ℝ)*0+c (m+1)- ((m+2:ℕ):ℝ)*p)):=
      iP (fun _=>(eE _).le) G U
     rw[←D];exact I.tsum_lt_tsum G E U
    have Q:(1/2:ℝ)≤1-exp (0-p):=by
     have:exp (-p)≤1/2:=by
      rw[show(1/2:ℝ)=exp (-log 2) by
       rw[mc,iz (by norm_num),one_div]]
      exact f8.mpr (by linarith only[g])
     simpa only[mo] using(by linarith only[this]:(1/2:ℝ)≤1-exp (-p))
    linarith only[e,M,Q]
   have P:=hereditary_seven_way_coincidence ⟨fun _=>0,br⟩ bo bp mK.2.2.2.1 mK.2.2.2.2.1 Z B
   have f:variationalPressure dK (el s)=(p:fW):=(by rw[←P.2.2.2.2.2.2.2.1,b];exact l)
   refine⟨B,p,⟨R,A⟩,?_,by dsimp only[el] at b;rw[b];exact(O T N hT).2.2,
    by dsimp only[el] at b;rw[b];exact J,f,P.2.2.2.2.2.2.2.2.2 (by rw[f];exact jN p)⟩
   have C:c 0=0:=fp rfl;have X:(∑' m:ℕ,exp (((m+1:ℕ):ℝ)*c 0+c (m+1)- ((m+2:ℕ):ℝ)*p))=1-exp (-p):=by
    simpa only[C,mo] using e
   rw[←X];refine mt fun m=>?_
   rw[C,kx,eP,sub_eq_add_neg,fN,v (m+1),neg_mul];congr 2;push_cast;ring
/-- Explicit past-dependence of Kempton's conditioned future pressure on `renewalShift`: at `φ = 0`,
the all-zero history `x₀ = 0` sees infinite future entropy `conditionedFuturePressure = ⊤`, whereas
every configuration `x ∈ renewalShift` with `x 0 ≥ 1` resets the spacing counter and sees exact
conditioned future entropy `log 2`. -/
theorem renewalShift_conditioned_future_past_dependence :
    conditionedFuturePressure renewalShift 0 (fun _ : ℤ => 0) = ⊤ ∧
      ∀ x ∈ renewalShift, 1 ≤ x 0 →
        conditionedFuturePressure renewalShift 0 x = ((Real.log 2 : ℝ) : EReal) := by
 refine⟨?_,fun x O N=>?_⟩
 · refine aH ((eV 1).mono fun L o=>?_).frequently
   have l:∀ K:ℕ,(K:ic)≤es dK 0 (fun _=>0) L:=fun K=>by
    let e:Fin K→{w:e7 ℕ//w.length=L}:= fun m=>⟨(m.1+1)::dL (L-1) 0,by simp;omega⟩
    have n:gJ e:=fun a b h=>Fin.ext (by
     have:=(List.cons.inj (fD Subtype.val h)).1;omega)
    have g:∀ m:Fin K,(1:ic)≤
      ⨆ (y:ℤ→ℕ) (_:y∈dK) (_:∀ j:ℤ,j≤0→y j=0) (_:dX (e m).1 y 1),ofReal (exp (dH 0 L (dP y))):=
     fun m=>by
      let y:ℤ→ℕ:=fun j=>if j=1 then m.1+1 else 0
      have z:y∈dK:=fun j f d k _=>by
       dsimp[y] at f ⊢;split_ifs at f with E
       · subst E;exact eX (by omega)
       · omega
      refine gT y z (gT (fun j f=>eX (by omega)) (fun i=>by
        simp only[eC,e,y];by_cases I:i.1=0
        · simp[I]
        · obtain⟨u,p⟩:∃ u,i.1=u+1:=⟨i.1-1,by omega⟩
          have F:u<L-1:=by have:=lt_of_lt_of_eq i.2 (e m).2;omega
          have q:((m.1+1)::dL (L-1) 0)[i.1]'(by simp;omega)=0:=(by simp[p])
          rw[q,p,eX (by omega)]) ?_)
      simp[birkhoffSum]
    calc
     (K:ic)=∑ _:Fin K,(1:ic):=by simp
     _ ≤ ∑ m:Fin K,_:=e4 fun m _=>g m
     _ ≤ es dK 0 (fun _=>0) L:=by
      rw[←tsum_fintype (L:=.unconditional _)]
      exact fe n
       (fun w=>⨆ (y:ℤ→ℕ) (_:y∈dK) (_:∀ j:ℤ,j≤0→y j=0) (_:dX w.1 y 1),ofReal (exp (dH 0 L (dP y))))
   exact top_unique (ENNReal.le_of_forall_pos_le_add fun _ _ _=>by
    by_contra n
    obtain⟨K,q⟩:=exists_nat_gt (es dK 0 (fun _=>0) L).toReal
    have g:es dK 0 (fun _=>0) L≠⊤:=fun h=>by simp[h] at n
    have e:=ga g (l K)
    rw[iK] at e;linarith only[q,e])
 · have v:∀ L≥1,es dK 0 x L =
     ofReal ((2:ℝ)^(L-1)):=fun L o=>by
    let S:fw {w:e7 ℕ//w.length=L}:= cO (bu L L) L fun _ p=>bv p
    have D:∀ w:{w:e7 ℕ//w.length=L},
      (⨆ (y:ℤ→ℕ) (_:y∈dK) (_:∀ j:ℤ,j≤0→y j=x j) (_:dX w.1 y 1),ofReal (exp (dH 0 L (dP y))))=
       if w∈S then 1 else 0:=fun w=>by
     by_cases q:w∈S
     · rw[fp q];rcases(bw L L w.1).mp (cP.mp q) with⟨_,C⟩
       let y:ℤ→ℕ:=fun j=> if j≤0 then x j else if j≤(L:ℤ) then w.1.getD (j-1).toNat 0 else 0
       have z:y∈dK:=fun j f d k e=>by
        dsimp only[y] at f ⊢;by_cases p:j≤0
        · dsimp only[y] at e;rw[fp p] at f e;rw[fp (by omega)];exact O j f d k e
        · rw[eX p] at f;by_cases n:j≤(L:ℤ)
          · rw[fp n] at f;let t:=(j-1).toNat;have H:t<L:=by omega
            have B:t<w.1.length:=w.2.symm▸H;have g:w.1.getD (j-1).toNat 0=w.1[t]'B:=by
             change w.1.getD t 0=_;rw[eD,eG B,eT]
            rw[g] at f
            rcases(C ⟨t,B⟩).2 (by simpa only[eC] using f) with⟨A,G⟩;have l:¬(j-(d:ℤ)≤0):=by
             have J:w.1[t]'B≤t:=by simpa only[eC] using A
             dsimp only[y] at e;rw[eX p,fp n,g] at e;have M:j=(t:ℤ)+1:=by dsimp only[t];omega
             omega
            rw[eX l,fp (by omega)]
            have A:=G d k (by
             dsimp only[y] at e;rw[eX p,fp n,g] at e
             simpa only[eC] using e)
            simpa[show(j-(d:ℤ)-1).toNat=t-d by omega,eD,
             eG (by rw[w.2];omega:t-d<w.1.length)] using A
          · rw[eX n] at f;omega
       refine fB
        (fx fun _=>fx fun _=>fx fun _=>fx fun _=>by
         simp[birkhoffSum])
        (gT y z (gT (fun j f=>fp f) (fun i=>by
          have g:i.1<L:=lt_of_lt_of_eq i.2 w.2;dsimp only[y];rw[eX (by omega),fp (by omega)]
          simp only[l8,gc,eC,eD,eG i.2,eT])
         (by simp[birkhoffSum])))
     · rw[eX q];refine fB (fx fun y=>fx fun z=>fx fun n=> fx fun l=>False.elim (q ?_)) ke
       have p:w.1∈bu L L:=(bw L L w.1).mpr
        ⟨w.2,fun⟨t,C⟩=>by
         simp only[eC]
         have G:y ((1+t:ℕ):ℤ)=w.1[t]:=(by simpa only[Nat.cast_add,iR,eC] using l ⟨t,C⟩)
         have f:0<w.1[t]→w.1[t]≤t:=fun g=>by
          by_contra F
          have A:=z ((1+t:ℕ):ℤ) (by omega) (t+1) (by omega) (by omega)
          rw[show((1+t:ℕ):ℤ)-((t+1:ℕ):ℤ)=0 by omega,n 0 f7] at A;omega
         refine⟨by
              by_cases I:w.1[t]=0;· omega
              · have:=f (by omega);omega,
          fun g=>⟨f g,fun d k e=>by
           have:=f g
           have A:=z ((1+t:ℕ):ℤ) (by omega) d k (by omega);have B:=l ⟨t-d,by omega⟩
           simp only[eC,show(1:ℤ)+((t-d:ℕ):ℤ)=((1+t:ℕ):ℤ)-(d:ℤ) by omega] at B
           exact B.symm.trans A⟩⟩⟩
       exact cP.mpr p
    dsimp only[es,futurePartition];simp_rw[D]
    rw[lm (s:=S) fun w k=>eX k,eS rfl fun w e=>fp e,f5,fo,gv];have f:(S.card:ℝ)=(2:ℝ)^(L-1):=by
     have E:(S.card:ℝ)=bB (fun a=>if a=0 then (1:ℝ) else 1^a) L L:=by
      unfold bB
      have e:∀ u,bx (fun a=>if a=0 then (1:ℝ) else 1^a) u=1:=
       fun u=>by
        induction u with
        | nil=>simp[bx]
        | cons a tl ih=>simp only[bx,iv,iO];change _*bx _ tl=1;rw[ih,gv];split_ifs<;>simp
      have g:S.card=(bu L L).card:=by simp[S,cO]
      simp only[g,e,f5,fo,gv]
     rw[E,bH 1 L f7,eX (by omega),one_add_one_eq_two]
    rw[←f,ENNReal.ofReal_natCast]
   have c:∀ L≥1,es dK 0 x L =
     ofReal ((1/2:ℝ)*(2:ℝ)^L):=fun L o=>by
    rw[v L o];congr 1
    obtain⟨r,rfl⟩:∃ r,L=r+1:=⟨L-1,by omega⟩;simp[gz];ring
   refine fB (bc (by norm_num) (by norm_num) ((eV 1).mono fun L o=>(c L o).le))
    (bd (by norm_num) (by norm_num) ((eV 1).mono fun L o=>(c L o).ge)
     ((eV 1).mono fun L o=>by dsimp only[es,dK] at c;rw[c L o];exact fz))
/-- Complete negative resolution of MathOverflow 187151 (Tom Kempton): there exist a countable
discrete alphabet `α`, a topologically mixing subshift `X ⊆ ℤ → α`, a forbidden-word presentation
`F` with topologically mixing upper shifts `upperShift F n` (property (1)), a symbol-wise
bounded-memory transition presentation `(T, N)` (property (2)) obeying strong history-free
transition mixing (property (3)), and a continuous, bounded-above, locally Hölder (and even
one-symbol locally constant and strongly one-symbol exponentially summable) potential `φ` with
finite cylinder-independent upper Gurevich pressures and lower topological pressures exceeding `⊥`,
for which the lower topological pressure limit `⨆ n, topPressure (lowerShift T n) φ` is strictly
smaller than the upper Gurevich pressure limit `⨅ n, gurevichPressure (upperShift F n) φ`. -/
theorem mathoverflow_187151 :
    ¬ (∀ (α : Type) [Countable α] [Nonempty α] [TopologicalSpace α] [DiscreteTopology α]
        (X : Set (ℤ → α)) (F : ℕ → List α) (T : ℕ → List α × α) (N : α → ℕ)
        (φ : (ℤ → α) → ℝ),
        IsSubshift X →
        IsTopologicallyMixing X →
        IsForbiddenPresentation X F →
        (∀ n : ℕ, IsTopologicallyMixing (upperShift F n)) →
        IsTransitionPresentation X T N →
        IsStronglyTransitionMixing X T →
        Continuous φ →
        IsLocallyHolder φ →
        IsBoundedAbove φ →
        (∀ n : ℕ, ∀ a : α, gurevichPressureAt (upperShift F n) φ a =
          gurevichPressure (upperShift F n) φ) →
        (∀ n : ℕ, gurevichPressure (upperShift F n) φ < ⊤) →
        (∃ n : ℕ, ⊥ < topPressure (lowerShift T n) φ) →
        (⨆ n : ℕ, topPressure (lowerShift T n) φ) =
          (⨅ n : ℕ, gurevichPressure (upperShift F n) φ)) := by
 intro k;let _:g3 e5:=⊥
 have:jh e5:=⟨rfl⟩
 let _:gM e5:=⊤
 have:gR e5:=⟨fun _=>trivial⟩
 have:Nonempty e5:=⟨.one⟩
 have:Countable e5:=
  Function.Injective.countable (f:=db) fun a b h=>by
   simpa only[dc] using fD ee h
 have d:=cascadeShift_presentations_and_mixing
 have c:=cascadeShift_oneSymbol_summable_disproof (A:=10) (by norm_num)
 have g:=c.2.2.2.2.2.2.2.2.1 d3 ep d.2.2.1;have m:=(c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 d5 d.2.1).1
 have l:=k e5 d0 d5 d3 ep (d9 10) d.1 d.2.2.2.2.2.1 d.2.1 d.2.2.2.2.2.2 d.2.2.1 d.2.2.2.1
  c.1 c.2.1 c.2.2.2.1 c.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.1 g.2
 have p:(⨆ n:ℕ,dT (dQ d3 n) (d9 10))≤ ((log (5/2):ℝ):fW):=by
  simpa only[show(2:ℝ)≤10 by norm_num,↓reduceIte] using g.1
 have o:((35/6:ℝ):fW)≤ (⨅ n:ℕ,dN (dM d5 n) (d9 10)):=by
  simpa only[show(2/3:ℝ)*10-5/6=35/6 by norm_num] using m
 have j:(35/6:ℝ)≤log (5/2):= fI.mp (o.trans (l▸p))
 have e:log (5/2)≤3/2:=(by linarith only[iB (by norm_num:(0:ℝ)<5/2)]);linarith only[j,e]
end

end Mathoverflow187151

open OMA.S_mo_187151 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187151.main) := by
 intro h
 exact Mathoverflow187151.mathoverflow_187151 fun α _ _ _ _ X F T N φ hsub hmix hF hup hT hst
   hcont hH hbd hcyl hfin hbot=>by
  rcases h α X F T N φ hsub hmix hF hT hst hup hcont hH hbd hcyl hfin hbot with⟨p,hlo,hhi⟩
  have hld:∀{u v:ENNReal} (L:ℕ),u≤v→erealLogDiv u L≤erealLogDiv v L:=
   fun {u v} L huv=>by
    by_cases hu:u=0
    · simp only[erealLogDiv,hu,↓reduceIte,bot_le]
    by_cases hv:v=⊤
    · simp only[erealLogDiv,hv,ENNReal.top_ne_zero,↓reduceIte,le_top]
    have hut:u≠⊤:=ne_top_of_le_ne_top hv huv
    have hv0:v≠0:=fun h=>hu (le_bot_iff.mp (by rwa[h] at huv))
    simp only[erealLogDiv,hu,hut,hv0,hv,↓reduceIte]
    exact EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' L) (EReal.coe_le_coe_iff.mpr
     (Real.log_le_log (ENNReal.toReal_pos hu hut) (ENNReal.toReal_mono hv huv)))
  have hlmono:Monotone fun n:ℕ=>topPressure (lowerShift T n) φ:=fun m n hmn=>
   Filter.limsup_le_limsup (Filter.Eventually.of_forall fun L=>hld L (ENNReal.tsum_le_tsum fun w=>
     iSup_le fun x=>iSup_le fun hx=>iSup_le fun hoc=>
      le_iSup_of_le x (le_iSup_of_le (fun j=>let ⟨i,hi,hm⟩:=hx j
       ⟨i,lt_of_lt_of_le hi hmn,hm⟩) (le_iSup_of_le hoc le_rfl))))
  have humono:Antitone fun n:ℕ=>gurevichPressure (upperShift F n) φ:=fun m n hmn=>
   iSup_mono fun a=>Filter.limsup_le_limsup (Filter.Eventually.of_forall fun L=> hld L (by
     refine ENNReal.tsum_comp_le_tsum_of_injective
      (f:=fun z:{x:ℤ→α//x∈upperShift F n∧shift^[L] x=x∧x 0=a}=>
       (⟨z.1,fun i hi=>z.2.1 i (lt_of_lt_of_le hi hmn),z.2.2⟩:
        {x:ℤ→α//x∈upperShift F m∧shift^[L] x=x∧x 0=a}))
      (fun _ _ he=>Subtype.ext (congrArg (fun z=>z.1) he))
      (fun z=>ENNReal.ofReal (Real.exp (birkhoffSum φ L z.1)))))
  exact(tendsto_nhds_unique (tendsto_atTop_iSup hlmono) hlo).trans
   (tendsto_nhds_unique (tendsto_atTop_iInf humono) hhi).symm
