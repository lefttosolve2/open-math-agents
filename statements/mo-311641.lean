import Mathlib

/-!
# Counting and recognizing region–halfplane incidence graphs

Source: https://mathoverflow.net/questions/311641/combinatorial-region-halfplane-incidence-structures
Question by Mikhail Tikhomirov. Formalization by Codex for PEIWEIWU-AYS.

Question 1 asks how many bipartition-preserving isomorphism types occur for
n chosen halfplanes whose boundary lines are in general position, at least
asymptotically. We state the answer on the logarithmic scale,
I(n) = n^(3n + o(n)). The source asks for the asymptotic; it does not
conjecture the coefficient 3. Question 2 asks for the complexity of recognizing an incidence graph. We
express its decision version by polynomial-time equivalence to feasibility
of a real arithmetic circuit, using explicitly encoded binary inputs.

A point away from every boundary contributes one membership vector. Each
realized vector labels a single region because its fiber is a nonempty
intersection of open halfplanes and hence convex. The unordered set of
vectors forgets the region labels. Permuting the coordinates forgets the
halfplane labels and preserves the two parts of the graph.
-/

namespace OMA.S_mo_311641

/-- The chosen side is the set where a*x + b*y + c is positive. -/
structure Halfplane where
  a : ℝ
  b : ℝ
  c : ℝ

def Halfplane.eval (h : Halfplane) (p : ℝ × ℝ) : ℝ :=
  h.a * p.1 + h.b * p.2 + h.c

/-- Every boundary is a line, no two are parallel, and no three meet. -/
def GeneralPosition {n : ℕ} (H : Fin n → Halfplane) : Prop :=
  (∀ i, (H i).a ≠ 0 ∨ (H i).b ≠ 0) ∧
  (∀ i j, i ≠ j → (H i).a * (H j).b ≠ (H i).b * (H j).a) ∧
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    ¬ ∃ p : ℝ × ℝ, (H i).eval p = 0 ∧ (H j).eval p = 0 ∧ (H k).eval p = 0

/-- One row for every region, with a coordinate for each chosen halfplane. -/
abbrev RegionRows (n : ℕ) := Finset (Fin n → Bool)

def Realizable {n : ℕ} (R : RegionRows n) : Prop :=
  ∃ H : Fin n → Halfplane, GeneralPosition H ∧
    ∀ w : Fin n → Bool, w ∈ R ↔ ∃ p : ℝ × ℝ,
      ∀ i, if w i then 0 < (H i).eval p else (H i).eval p < 0

def relabelingClass {n : ℕ} (R : RegionRows n) : Set (RegionRows n) :=
  {T | ∃ σ : Equiv.Perm (Fin n), ∀ w : Fin n → Bool, w ∈ T ↔ w ∘ σ ∈ R}

/-- The image is finite because it is indexed by subsets of the finite Boolean cube. -/
noncomputable def incidenceCount (n : ℕ) : ℕ :=
  (relabelingClass '' {R : RegionRows n | Realizable R}).ncard

namespace Recognition

/-- A natural number is written as k ones, a zero, and its k ordinary binary digits
(least significant first). Zero has k = 0 and code [false]. Thus successive numbers are
unambiguously separated, using 2k+1 bits each. -/
def numberCode (u : ℕ) : List Bool :=
  List.replicate u.bits.length true ++ [false] ++ u.bits

/-- Straight-line real arithmetic circuits. Each input gate introduces an independent
real. Every arithmetic gate may only use earlier gates, as checked below. -/
inductive Gate (n : ℕ) where
  | input | one
  | neg (a : Fin n)
  | add (a b : Fin n)
  | mul (a b : Fin n)

def gateCode {n : ℕ} : Gate n → List Bool
  | .input => [false,false,false]
  | .one => [false,false,true]
  | .neg a => [false,true,false] ++ numberCode a.val
  | .add a b => [false,true,true] ++ numberCode a.val ++ numberCode b.val
  | .mul a b => [true,false,false] ++ numberCode a.val ++ numberCode b.val

def circuitCode {n : ℕ} (C : Fin n → Gate n) : List Bool :=
  numberCode n ++ (List.ofFn C).flatMap gateCode

def gateHolds {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : Gate n → Prop
  | .input => True
  | .one => v i = 1
  | .neg a => a < i ∧ v i = -v a
  | .add a b => a < i ∧ b < i ∧ v i = v a + v b
  | .mul a b => a < i ∧ b < i ∧ v i = v a * v b

/-- The last gate must vanish for some assignment of real inputs. This is a standard
ETR-complete language: a conjunction of zero tests uses a sum of squares and a
disjunction uses a product. Strict positivity of t is expressed by t*z^2 = 1
with a fresh real z. Arbitrary integer constants are assembled by binary doubling.
Sharing gates keeps these transformations polynomial in the input length. -/
def circuitYes (w : List Bool) : Prop :=
  ∃ (n : ℕ) (C : Fin (n+1) → Gate (n+1)), circuitCode C = w ∧
    ∃ v : Fin (n+1) → ℝ, v (Fin.last n) = 0 ∧ ∀ i, gateHolds v i (C i)

/-- The matrix header gives both dimensions. The body has exactly one bit per cell
in row-major order. Width zero therefore still records the number of input rows. -/
def matrixCode (n : ℕ) (rows : List (Fin n → Bool)) : List Bool :=
  numberCode n ++ numberCode rows.length ++ rows.flatMap (fun row => List.ofFn row)

/-- A well-formed yes instance lists every region exactly once. The geometry of
the chosen sides and the unlabelled regions is supplied by the same predicate
used in the counting question. Any noncanonical or malformed bit string is a no
instance of the corresponding language. -/
def matrixYes (realizable : {n : ℕ} → Finset (Fin n → Bool) → Prop) (w : List Bool) : Prop :=
  ∃ (n : ℕ) (rows : List (Fin n → Bool)), matrixCode n rows = w ∧ rows.Nodup ∧
    rows.length = (n+1).choose 2 + 1 ∧ realizable rows.toFinset

/-- A total deterministic polynomial-time many-one reduction on binary strings.
Mathlib's machine is timed in the actual number of input bits. -/
def polyReduces (A B : List Bool → Prop) : Prop :=
  ∃ f : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id f) ∧
    ∀ w, A w ↔ B (f w)

/-- Question 2, specialized to Realizable in the statement. Membership uses line
coefficients and one witness point for each of the prescribed distinct rows.
General position bounds the number of regions by the prescribed row count.
For hardness, the planar reduction from SIMPLE STRETCHABILITY of Kang and
Müller extracts the full list of cells of a simple pseudoline arrangement.
See https://doi.org/10.1007/s00454-012-9394-8 . -/
def Complete (realizable : {n : ℕ} → Finset (Fin n → Bool) → Prop) : Prop :=
  polyReduces circuitYes (matrixYes realizable) ∧ polyReduces (matrixYes realizable) circuitYes

end Recognition

theorem main :
    Filter.Tendsto
      (fun n : ℕ => Real.log (incidenceCount n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))
      Filter.atTop (nhds (3 : ℝ)) ∧
    Recognition.Complete (@Realizable) := by
  sorry

end OMA.S_mo_311641
