import OMAStatements.S_oeis_a390791
import Mathlib.Data.Set.Card
import Mathlib.Data.List.ReduceOption
import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finite.Sigma
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Proof by a column transfer. A path is cut at the four vertices of its first column. Each gap between
two consecutive first-column vertices is a vertical edge, the outside part of the path, or a run in
the later columns; deleting the first column gives a bijection between paths of a strip of width
m + 1 and pairs of a finite skeleton and a path of width m in one of 68 boundary states. The skeleton
table, the width one counts and one vector identity are checked by kernel computation; linearity
then gives the recurrence for every n.
-/

namespace A390791Proof

abbrev St := Fin 4 ⊕ (Fin 4 × Fin 4 × Fin 4)
abbrev Sk := Fin 4 × Fin 4 × Fin 4 × Fin 3 × Fin 3 × Fin 3

def stA : St → Fin 4
  | .inl a => a
  | .inr (a, _, _) => a

def isTri : St → Bool
  | .inl _ => false
  | .inr _ => true

def sx : St → Fin 4
  | .inl _ => 0
  | .inr (_, x, _) => x

def sy : St → Fin 4
  | .inl _ => 0
  | .inr (_, _, y) => y

def nStar : St → ℕ
  | .inl _ => 0
  | .inr _ => 1

abbrev cadjP (r s : Fin 4) : Prop := (r.val + 1) % 4 = s.val ∨ (s.val + 1) % 4 = r.val

abbrev GapP (s : St) (k : Fin 3) (r r' : Fin 4) : Prop :=
  (k = 0 → cadjP r r') ∧ (k = 1 → isTri s = true ∧ r = sx s ∧ r' = sy s)

def oneB (k : Fin 3) : ℕ := if k = 1 then 1 else 0

abbrev ValidP (s : St) (σ : Sk) : Prop :=
  [stA s, σ.1, σ.2.1, σ.2.2.1].Nodup ∧ GapP s σ.2.2.2.1 (stA s) σ.1 ∧
    GapP s σ.2.2.2.2.1 σ.1 σ.2.1 ∧ GapP s σ.2.2.2.2.2 σ.2.1 σ.2.2.1 ∧
    oneB σ.2.2.2.1 + oneB σ.2.2.2.2.1 + oneB σ.2.2.2.2.2 = nStar s ∧
    ¬ (σ.2.2.2.1 = 2 ∧ σ.2.2.2.2.1 = 2) ∧ ¬ (σ.2.2.2.2.1 = 2 ∧ σ.2.2.2.2.2 = 2) ∧ σ.2.2.2.2.2 ≠ 2

abbrev Valid1P (s : St) (σ : Sk) : Prop :=
  [stA s, σ.1, σ.2.1, σ.2.2.1].Nodup ∧ GapP s σ.2.2.2.1 (stA s) σ.1 ∧
    GapP s σ.2.2.2.2.1 σ.1 σ.2.1 ∧ GapP s σ.2.2.2.2.2 σ.2.1 σ.2.2.1 ∧
    oneB σ.2.2.2.1 + oneB σ.2.2.2.2.1 + oneB σ.2.2.2.2.2 = nStar s ∧
    σ.2.2.2.1 ≠ 2 ∧ σ.2.2.2.2.1 ≠ 2 ∧ σ.2.2.2.2.2 ≠ 2 ∧ σ.2.2.1 = 2

def cadjB (r s : Fin 4) : Bool := (r.val + 1) % 4 == s.val || (s.val + 1) % 4 == r.val

def gapB (s : St) (k : Fin 3) (r r' : Fin 4) : Bool :=
  (k != 0 || cadjB r r') && (k != 1 || (isTri s && r == sx s && r' == sy s))

def rowsB (a b c d : Fin 4) : Bool := a != b && a != c && a != d && b != c && b != d && c != d

def validB (s : St) (σ : Sk) : Bool :=
  rowsB (stA s) σ.1 σ.2.1 σ.2.2.1 && gapB s σ.2.2.2.1 (stA s) σ.1 &&
    gapB s σ.2.2.2.2.1 σ.1 σ.2.1 && gapB s σ.2.2.2.2.2 σ.2.1 σ.2.2.1 &&
    (oneB σ.2.2.2.1 + oneB σ.2.2.2.2.1 + oneB σ.2.2.2.2.2 == nStar s) &&
    !(σ.2.2.2.1 == 2 && σ.2.2.2.2.1 == 2) && !(σ.2.2.2.2.1 == 2 && σ.2.2.2.2.2 == 2) &&
    σ.2.2.2.2.2 != 2

def valid1B (s : St) (σ : Sk) : Bool :=
  rowsB (stA s) σ.1 σ.2.1 σ.2.2.1 && gapB s σ.2.2.2.1 (stA s) σ.1 &&
    gapB s σ.2.2.2.2.1 σ.1 σ.2.1 && gapB s σ.2.2.2.2.2 σ.2.1 σ.2.2.1 &&
    (oneB σ.2.2.2.1 + oneB σ.2.2.2.2.1 + oneB σ.2.2.2.2.2 == nStar s) &&
    σ.2.2.2.1 != 2 && σ.2.2.2.2.1 != 2 && σ.2.2.2.2.2 != 2 && σ.2.2.1 == 2

theorem rowsB_iff : ∀ a b c d : Fin 4, rowsB a b c d = true ↔ [a, b, c, d].Nodup := by
  decide

theorem gapB_iff : ∀ (s : St) (k : Fin 3) (r r' : Fin 4), gapB s k r r' = true ↔ GapP s k r r' := by
  decide

theorem noGB_iff : ∀ k k' : Fin 3, (!(k == 2 && k' == 2)) = true ↔ ¬ (k = 2 ∧ k' = 2) := by
  decide

theorem neB_iff : ∀ k : Fin 3, (k != 2) = true ↔ k ≠ 2 := by
  decide

theorem validB_iff (s : St) (σ : Sk) : validB s σ = true ↔ ValidP s σ := by
  simp only [validB, ValidP, Bool.and_eq_true, rowsB_iff, gapB_iff, noGB_iff, neB_iff, beq_iff_eq,
    and_assoc]

theorem valid1B_iff (s : St) (σ : Sk) : valid1B s σ = true ↔ Valid1P s σ := by
  simp only [valid1B, Valid1P, Bool.and_eq_true, rowsB_iff, gapB_iff, neB_iff, beq_iff_eq,
    and_assoc]

def tOf (s : St) (σ : Sk) : St :=
  if σ.2.2.2.1 = 2 then .inr (stA s, σ.1, σ.2.2.1)
  else if σ.2.2.2.2.1 = 2 then .inr (σ.1, σ.2.1, σ.2.2.1) else .inl σ.2.2.1

def idx : St → ℕ
  | .inl a => a.val
  | .inr (a, x, y) => 4 + 16 * a.val + 4 * x.val + y.val

def tableL : List (List Sk) := [
  [(1, 2, 3, 0, 0, 0), (1, 2, 3, 0, 2, 0), (1, 2, 3, 2, 0, 0), (1, 3, 2, 0, 2, 0), (3, 1, 2, 0, 2, 0), (3, 2, 1, 0, 0, 0), (3, 2, 1, 0, 2, 0), (3, 2, 1, 2, 0, 0)],
  [(0, 2, 3, 0, 2, 0), (0, 3, 2, 0, 0, 0), (0, 3, 2, 0, 2, 0), (0, 3, 2, 2, 0, 0), (2, 0, 3, 0, 2, 0), (2, 3, 0, 0, 0, 0), (2, 3, 0, 0, 2, 0), (2, 3, 0, 2, 0, 0)],
  [(1, 0, 3, 0, 0, 0), (1, 0, 3, 0, 2, 0), (1, 0, 3, 2, 0, 0), (1, 3, 0, 0, 2, 0), (3, 0, 1, 0, 0, 0), (3, 0, 1, 0, 2, 0), (3, 0, 1, 2, 0, 0), (3, 1, 0, 0, 2, 0)],
  [(0, 1, 2, 0, 0, 0), (0, 1, 2, 0, 2, 0), (0, 1, 2, 2, 0, 0), (0, 2, 1, 0, 2, 0), (2, 0, 1, 0, 2, 0), (2, 1, 0, 0, 0, 0), (2, 1, 0, 0, 2, 0), (2, 1, 0, 2, 0, 0)],
  [],
  [(1, 2, 3, 1, 0, 0), (1, 2, 3, 1, 2, 0), (1, 3, 2, 1, 2, 0)],
  [],
  [(3, 1, 2, 1, 2, 0), (3, 2, 1, 1, 0, 0), (3, 2, 1, 1, 2, 0)],
  [],
  [],
  [(1, 2, 3, 0, 1, 0), (1, 2, 3, 2, 1, 0), (3, 1, 2, 0, 2, 1)],
  [(1, 3, 2, 0, 1, 0), (1, 3, 2, 2, 1, 0), (2, 1, 3, 2, 0, 1)],
  [],
  [(3, 2, 1, 0, 0, 1), (3, 2, 1, 0, 2, 1), (3, 2, 1, 2, 0, 1)],
  [],
  [(1, 2, 3, 0, 0, 1), (1, 2, 3, 0, 2, 1), (1, 2, 3, 2, 0, 1)],
  [],
  [(2, 3, 1, 2, 0, 1), (3, 1, 2, 0, 1, 0), (3, 1, 2, 2, 1, 0)],
  [(1, 3, 2, 0, 2, 1), (3, 2, 1, 0, 1, 0), (3, 2, 1, 2, 1, 0)],
  [],
  [],
  [],
  [(0, 2, 3, 0, 1, 0), (0, 2, 3, 2, 1, 0), (3, 0, 2, 2, 0, 1)],
  [(0, 3, 2, 0, 1, 0), (0, 3, 2, 2, 1, 0), (2, 0, 3, 0, 2, 1)],
  [(0, 2, 3, 1, 2, 0), (0, 3, 2, 1, 0, 0), (0, 3, 2, 1, 2, 0)],
  [],
  [(2, 0, 3, 1, 2, 0), (2, 3, 0, 1, 0, 0), (2, 3, 0, 1, 2, 0)],
  [],
  [(2, 0, 3, 0, 1, 0), (2, 0, 3, 2, 1, 0), (3, 2, 0, 2, 0, 1)],
  [],
  [],
  [(0, 2, 3, 0, 2, 1), (2, 3, 0, 0, 1, 0), (2, 3, 0, 2, 1, 0)],
  [(2, 3, 0, 0, 0, 1), (2, 3, 0, 0, 2, 1), (2, 3, 0, 2, 0, 1)],
  [],
  [(0, 3, 2, 0, 0, 1), (0, 3, 2, 0, 2, 1), (0, 3, 2, 2, 0, 1)],
  [],
  [],
  [(3, 0, 1, 0, 0, 1), (3, 0, 1, 0, 2, 1), (3, 0, 1, 2, 0, 1)],
  [],
  [(1, 0, 3, 0, 0, 1), (1, 0, 3, 0, 2, 1), (1, 0, 3, 2, 0, 1)],
  [(1, 0, 3, 0, 1, 0), (1, 0, 3, 2, 1, 0), (3, 1, 0, 0, 2, 1)],
  [],
  [],
  [(0, 1, 3, 2, 0, 1), (1, 3, 0, 0, 1, 0), (1, 3, 0, 2, 1, 0)],
  [],
  [(1, 0, 3, 1, 0, 0), (1, 0, 3, 1, 2, 0), (1, 3, 0, 1, 2, 0)],
  [],
  [(3, 0, 1, 1, 0, 0), (3, 0, 1, 1, 2, 0), (3, 1, 0, 1, 2, 0)],
  [(1, 3, 0, 0, 2, 1), (3, 0, 1, 0, 1, 0), (3, 0, 1, 2, 1, 0)],
  [(0, 3, 1, 2, 0, 1), (3, 1, 0, 0, 1, 0), (3, 1, 0, 2, 1, 0)],
  [],
  [],
  [],
  [(0, 1, 2, 0, 1, 0), (0, 1, 2, 2, 1, 0), (2, 0, 1, 0, 2, 1)],
  [(0, 2, 1, 0, 1, 0), (0, 2, 1, 2, 1, 0), (1, 0, 2, 2, 0, 1)],
  [],
  [(2, 1, 0, 0, 0, 1), (2, 1, 0, 0, 2, 1), (2, 1, 0, 2, 0, 1)],
  [],
  [(0, 1, 2, 0, 0, 1), (0, 1, 2, 0, 2, 1), (0, 1, 2, 2, 0, 1)],
  [],
  [(1, 2, 0, 2, 0, 1), (2, 0, 1, 0, 1, 0), (2, 0, 1, 2, 1, 0)],
  [(0, 2, 1, 0, 2, 1), (2, 1, 0, 0, 1, 0), (2, 1, 0, 2, 1, 0)],
  [],
  [],
  [(0, 1, 2, 1, 0, 0), (0, 1, 2, 1, 2, 0), (0, 2, 1, 1, 2, 0)],
  [],
  [(2, 0, 1, 1, 2, 0), (2, 1, 0, 1, 0, 0), (2, 1, 0, 1, 2, 0)],
  []]

def V1 : List ℤ := [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0]

def V2 : List ℤ := [6, 0, 4, 0, 0, 2, 0, 2, 0, 0, 3, 0, 0, 2, 0, 2, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]

def V3 : List ℤ := [0, 22, 0, 22, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 9, 9, 0, 9, 0, 0, 0, 0, 9, 8, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 9, 0, 0, 0, 9, 0, 0, 8, 0, 10, 0, 0, 9, 0, 0, 9, 0, 9, 0]

def V4 : List ℤ := [100, 0, 96, 0, 0, 41, 0, 41, 0, 0, 41, 0, 0, 40, 0, 40, 0, 0, 41, 0, 0, 0, 41, 0, 0, 0, 0, 0, 39, 0, 0, 0, 0, 0, 0, 0, 0, 40, 0, 40, 39, 0, 0, 0, 0, 39, 0, 39, 39, 0, 0, 0, 0, 0, 41, 0, 0, 0, 0, 0, 39, 0, 0, 0, 0, 0, 0, 0]

def V5 : List ℤ := [0, 436, 0, 436, 0, 0, 0, 0, 0, 0, 0, 177, 0, 0, 0, 0, 0, 177, 0, 0, 0, 0, 0, 177, 177, 0, 179, 0, 0, 0, 0, 179, 178, 0, 178, 0, 0, 0, 0, 0, 0, 0, 0, 179, 0, 0, 0, 0, 0, 179, 0, 0, 0, 177, 0, 0, 178, 0, 178, 0, 0, 179, 0, 0, 177, 0, 179, 0]

def V6 : List ℤ := [1940, 0, 1940, 0, 0, 793, 0, 793, 0, 0, 791, 0, 0, 792, 0, 792, 0, 0, 791, 0, 0, 0, 791, 0, 0, 0, 0, 0, 793, 0, 0, 0, 0, 0, 0, 0, 0, 792, 0, 792, 793, 0, 0, 0, 0, 791, 0, 791, 793, 0, 0, 0, 0, 0, 791, 0, 0, 0, 0, 0, 793, 0, 0, 0, 0, 0, 0, 0]

def V7 : List ℤ := [0, 8632, 0, 8632, 0, 0, 0, 0, 0, 0, 0, 3523, 0, 0, 0, 0, 0, 3523, 0, 0, 0, 0, 0, 3523, 3523, 0, 3525, 0, 0, 0, 0, 3525, 3526, 0, 3522, 0, 0, 0, 0, 0, 0, 0, 0, 3525, 0, 0, 0, 0, 0, 3525, 0, 0, 0, 3523, 0, 0, 3526, 0, 3522, 0, 0, 3525, 0, 0, 3523, 0, 3525, 0]

def V8 : List ℤ := [38404, 0, 38412, 0, 0, 15679, 0, 15679, 0, 0, 15677, 0, 0, 15680, 0, 15680, 0, 0, 15677, 0, 0, 0, 15677, 0, 0, 0, 0, 0, 15683, 0, 0, 0, 0, 0, 0, 0, 0, 15680, 0, 15680, 15683, 0, 0, 0, 0, 15681, 0, 15681, 15683, 0, 0, 0, 0, 0, 15677, 0, 0, 0, 0, 0, 15683, 0, 0, 0, 0, 0, 0, 0]

def V9 : List ℤ := [0, 170896, 0, 170896, 0, 0, 0, 0, 0, 0, 0, 69769, 0, 0, 0, 0, 0, 69769, 0, 0, 0, 0, 0, 69769, 69769, 0, 69767, 0, 0, 0, 0, 69767, 69770, 0, 69766, 0, 0, 0, 0, 0, 0, 0, 0, 69767, 0, 0, 0, 0, 0, 69767, 0, 0, 0, 69769, 0, 0, 69770, 0, 69766, 0, 0, 69767, 0, 0, 69769, 0, 69767, 0]

def V10 : List ℤ := [760396, 0, 760404, 0, 0, 310429, 0, 310429, 0, 0, 310431, 0, 0, 310432, 0, 310432, 0, 0, 310431, 0, 0, 0, 310431, 0, 0, 0, 0, 0, 310433, 0, 0, 0, 0, 0, 0, 0, 0, 310432, 0, 310432, 310433, 0, 0, 0, 0, 310435, 0, 310435, 310433, 0, 0, 0, 0, 0, 310431, 0, 0, 0, 0, 0, 310433, 0, 0, 0, 0, 0, 0, 0]

def table (s : St) : List Sk := tableL.getD (idx s) []

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem table_complete_l : ∀ a : Fin 4, ∀ σ : Sk, validB (.inl a) σ = true → σ ∈ table (.inl a) := by
  decide +kernel

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem table_complete_r : ∀ a x y : Fin 4, ∀ σ : Sk, validB (.inr (a, x, y)) σ = true →
    σ ∈ table (.inr (a, x, y)) := by
  decide +kernel

theorem table_sound : ∀ s : St, ∀ σ ∈ table s, validB s σ = true := by
  decide +kernel

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem table_nodup_l : ∀ a : Fin 4, (table (.inl a)).Nodup := by
  decide +kernel

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem table_nodup_r : ∀ a x y : Fin 4, (table (.inr (a, x, y))).Nodup := by
  decide +kernel

theorem base_count : ∀ s : St,
    ((Finset.univ.filter fun σ => valid1B s σ = true).card : ℤ) = V1.getD (idx s) 0 := by
  decide +kernel

theorem steps : ∀ s : St,
    V2.getD (idx s) 0 = ((table s).map fun σ => V1.getD (idx (tOf s σ)) 0).sum ∧
    V3.getD (idx s) 0 = ((table s).map fun σ => V2.getD (idx (tOf s σ)) 0).sum ∧
    V4.getD (idx s) 0 = ((table s).map fun σ => V3.getD (idx (tOf s σ)) 0).sum ∧
    V5.getD (idx s) 0 = ((table s).map fun σ => V4.getD (idx (tOf s σ)) 0).sum ∧
    V6.getD (idx s) 0 = ((table s).map fun σ => V5.getD (idx (tOf s σ)) 0).sum ∧
    V7.getD (idx s) 0 = ((table s).map fun σ => V6.getD (idx (tOf s σ)) 0).sum ∧
    V8.getD (idx s) 0 = ((table s).map fun σ => V7.getD (idx (tOf s σ)) 0).sum ∧
    V9.getD (idx s) 0 = ((table s).map fun σ => V8.getD (idx (tOf s σ)) 0).sum := by
  decide +kernel

theorem ident : ∀ s : St, V9.getD (idx s) 0 - 21 * V7.getD (idx s) 0 + 26 * V5.getD (idx s) 0 -
    44 * V3.getD (idx s) 0 + 8 * V1.getD (idx s) 0 = 0 := by
  decide +kernel

theorem initial : V2.getD 0 0 = 6 ∧ V4.getD 0 0 = 100 ∧ V6.getD 0 0 = 1940 ∧ V8.getD 0 0 = 38404 := by
  decide

theorem table_complete (s : St) (σ : Sk) (h : validB s σ = true) : σ ∈ table s := by
  rcases s with a | ⟨a, x, y⟩
  · exact table_complete_l a σ h
  · exact table_complete_r a x y σ h

theorem table_nodup (s : St) : (table s).Nodup := by
  rcases s with a | ⟨a, x, y⟩
  · exact table_nodup_l a
  · exact table_nodup_r a x y

/-! Strips with columns in N -/

abbrev V := Fin 4 × ℕ
abbrev Tok := Option V

def cadj (r s : Fin 4) : Prop := (r.val + 1) % 4 = s.val ∨ (s.val + 1) % 4 = r.val

def adjN (u v : V) : Prop :=
  (u.2 = v.2 ∧ cadj u.1 v.1) ∨ (u.1 = v.1 ∧ (u.2 + 1 = v.2 ∨ v.2 + 1 = u.2))

def exitOK (s : St) (u : V) : Prop := isTri s = true ∧ u = (sx s, 0)

def entryOK (s : St) (v : V) : Prop := isTri s = true ∧ v = (sy s, 0)

def rel (s : St) : Tok → Tok → Prop
  | some u, some v => adjN u v
  | some u, none => exitOK s u
  | none, some v => entryOK s v
  | none, none => False

def Config (s : St) (m : ℕ) : Set (List Tok) :=
  {T | T.reduceOption.Nodup ∧ (∀ v : V, v ∈ T.reduceOption ↔ v.2 < m) ∧ T.IsChain (rel s) ∧
    T.head? = some (some (stA s, 0)) ∧ T.getLast? = some (some (2, m - 1)) ∧ T.count none = nStar s}

def c0 : Tok → Bool
  | some (_, 0) => true
  | _ => false

theorem c0_eq_true {t : Tok} : c0 t = true ↔ ∃ r : Fin 4, t = some (r, 0) := by
  rcases t with _ | ⟨r, _ | c⟩ <;> simp [c0]

theorem c0_some_false {v : V} : c0 (some v) = false ↔ v.2 ≠ 0 := by
  rcases v with ⟨r, _ | c⟩ <;> simp [c0]

def lift (v : V) : V := (v.1, v.2 + 1)

def liftT (v : V) : Tok := some (lift v)

theorem lift_injective : Function.Injective lift := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [lift, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1
  simp only [Prod.mk.injEq, true_and]
  omega

theorem adjN_lift (a b : V) : adjN (lift a) (lift b) ↔ adjN a b := by
  simp only [adjN, lift]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr ⟨h1, by omega⟩

theorem map_liftT (Y : List V) : Y.map liftT = (Y.map lift).map some := by
  rw [List.map_map]
  rfl

def gapT (k : Fin 3) (Y : List V) : List Tok :=
  if k = 0 then [] else if k = 1 then [none] else Y.map liftT

def asm (r1 r2 r3 r4 : Fin 4) (k1 k2 k3 : Fin 3) (Y1 Y2 Y3 Y4 : List V) : List Tok :=
  some (r1, 0) :: (gapT k1 Y1 ++ some (r2, 0) :: (gapT k2 Y2 ++ some (r3, 0) ::
    (gapT k3 Y3 ++ some (r4, 0) :: Y4.map liftT)))

/-! The four column-0 tokens -/

theorem ro_filter_c0 (T : List Tok) :
    (T.filter c0).reduceOption = T.reduceOption.filter (fun v => v.2 == 0) := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    rcases t with _ | ⟨r, _ | c⟩
    · simp [c0, ih]
    · simp [c0, ih]
    · simp [c0, ih]

theorem eq_map_some_of (L : List Tok) (h : ∀ t ∈ L, t ≠ none) : L = L.reduceOption.map some := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    rcases t with _ | v
    · exact absurd rfl (h none (List.mem_cons_self))
    · simp only [List.reduceOption_cons_of_some, List.map_cons]
      rw [← ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

theorem four_c0 {s : St} {m : ℕ} {T : List Tok} (hT : T ∈ Config s (m + 1)) :
    ∃ r2 r3 r4 : Fin 4, [stA s, r2, r3, r4].Nodup ∧
      T.filter c0 = [some (stA s, 0), some (r2, 0), some (r3, 0), some (r4, 0)] := by
  obtain ⟨hnd, hcov, -, hhd, -, -⟩ := hT
  set G := T.reduceOption.filter (fun v => v.2 == 0) with hG
  have hGnd : G.Nodup := hnd.sublist List.filter_sublist
  have hGmem : ∀ v : V, v ∈ G ↔ v.2 = 0 := by
    intro v
    rw [hG, List.mem_filter, hcov]
    simp only [beq_iff_eq]
    omega
  have hperm : G.Perm [((0 : Fin 4), (0 : ℕ)), (1, 0), (2, 0), (3, 0)] := by
    rw [List.perm_ext_iff_of_nodup hGnd (by decide)]
    intro v
    rw [hGmem]
    rcases v with ⟨r, c⟩
    fin_cases r <;> simp
  have hlen : G.length = 4 := by rw [hperm.length_eq]; rfl
  have hF : T.filter c0 = G.map some := by
    rw [hG, ← ro_filter_c0]
    apply eq_map_some_of
    intro t ht
    rw [List.mem_filter] at ht
    obtain ⟨r, rfl⟩ := c0_eq_true.mp ht.2
    simp
  obtain ⟨T0, rfl⟩ : ∃ T0, T = some (stA s, 0) :: T0 := by
    rcases T with _ | ⟨t, T0⟩
    · simp at hhd
    · simp only [List.head?_cons, Option.some.injEq] at hhd
      exact ⟨T0, by rw [hhd]⟩
  match hGeq : G, hlen with
  | [g1, g2, g3, g4], _ =>
    have hm1 := (hGmem g1).mp (by simp)
    have hm2 := (hGmem g2).mp (by simp)
    have hm3 := (hGmem g3).mp (by simp)
    have hm4 := (hGmem g4).mp (by simp)
    have hg1 : g1 = (stA s, 0) := by
      have : (some (stA s, 0) :: T0).filter c0 = some (stA s, 0) :: T0.filter c0 := by
        simp [c0]
      rw [this] at hF
      simp only [List.map_cons, List.cons.injEq, Option.some.injEq] at hF
      exact hF.1.symm
    refine ⟨g2.1, g3.1, g4.1, ?_, ?_⟩
    · have hnd' := hGnd
      rw [hg1] at hnd'
      have e2 : g2 = (g2.1, 0) := Prod.ext rfl hm2
      have e3 : g3 = (g3.1, 0) := Prod.ext rfl hm3
      have e4 : g4 = (g4.1, 0) := Prod.ext rfl hm4
      rw [e2, e3, e4] at hnd'
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, and_true,
        or_false, List.nodup_nil, and_true] at hnd' ⊢
      exact hnd'
    · rw [hF, hg1]
      have e2 : g2 = (g2.1, 0) := Prod.ext rfl hm2
      have e3 : g3 = (g3.1, 0) := Prod.ext rfl hm3
      have e4 : g4 = (g4.1, 0) := Prod.ext rfl hm4
      rw [← e2, ← e3, ← e4]
      rfl

theorem split4 {T : List Tok} {c1 c2 c3 c4 : Tok} (h : T.filter c0 = [c1, c2, c3, c4]) :
    ∃ A0 A1 A2 A3 A4 : List Tok, T = A0 ++ c1 :: (A1 ++ c2 :: (A2 ++ c3 :: (A3 ++ c4 :: A4))) ∧
      (∀ t ∈ A0, c0 t = false) ∧ (∀ t ∈ A1, c0 t = false) ∧ (∀ t ∈ A2, c0 t = false) ∧
      (∀ t ∈ A3, c0 t = false) ∧ (∀ t ∈ A4, c0 t = false) := by
  obtain ⟨A0, B1, rfl, h0, -, hB1⟩ := List.filter_eq_cons_iff.mp h
  obtain ⟨A1, B2, rfl, h1, -, hB2⟩ := List.filter_eq_cons_iff.mp hB1
  obtain ⟨A2, B3, rfl, h2, -, hB3⟩ := List.filter_eq_cons_iff.mp hB2
  obtain ⟨A3, A4, rfl, h3, -, hB4⟩ := List.filter_eq_cons_iff.mp hB3
  refine ⟨A0, A1, A2, A3, A4, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht; simpa using h0 t ht
  · intro t ht; simpa using h1 t ht
  · intro t ht; simpa using h2 t ht
  · intro t ht; simpa using h3 t ht
  · intro t ht
    rw [List.filter_eq_nil_iff] at hB4
    simpa using hB4 t ht

/-! Gaps between consecutive column-0 tokens -/

theorem chain_mid {α : Type*} {R : α → α → Prop} {L1 L2 : List α} {x : α}
    (h : (L1 ++ x :: L2).IsChain R) : (L1 ++ [x]).IsChain R ∧ (x :: L2).IsChain R := by
  rw [List.isChain_append] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨List.isChain_append.mpr ⟨h1, List.isChain_singleton x, ?_⟩, h2⟩
  intro a ha b hb
  exact h3 a ha b (by simpa using hb)

theorem run_of_chain (s : St) : ∀ (v : V) (L : List Tok), v.2 ≠ 0 → (∀ t ∈ L, c0 t = false) →
    (some v :: L).IsChain (rel s) → ∃ Z : List V, L = Z.map some ∧ ∀ z ∈ Z, z.2 ≠ 0
  | _, [], _, _, _ => ⟨[], rfl, by simp⟩
  | v, t :: L, hv, hL, hch => by
    rw [List.isChain_cons_cons] at hch
    rcases t with _ | w
    · exfalso
      obtain ⟨-, h2⟩ := hch.1
      rw [h2] at hv
      exact hv rfl
    · have hw : w.2 ≠ 0 := c0_some_false.mp (hL (some w) List.mem_cons_self)
      obtain ⟨Z, hZ, hZc⟩ := run_of_chain s w L hw (fun t ht => hL t (List.mem_cons_of_mem _ ht)) hch.2
      refine ⟨w :: Z, by rw [hZ]; rfl, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hw
      · exact hZc z hz

theorem adj_zero_up {r : Fin 4} {w : V} (h : adjN (r, 0) w) (hw : w.2 ≠ 0) : w = (r, 1) := by
  rcases w with ⟨r', c⟩
  simp only [adjN] at h
  rcases h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact absurd h1.symm hw
  · simp only at h1 h2 hw
    subst h1
    simp only [Prod.mk.injEq, true_and]
    omega

theorem adj_up_zero {r : Fin 4} {w : V} (h : adjN w (r, 0)) (hw : w.2 ≠ 0) : w = (r, 1) := by
  rcases w with ⟨r', c⟩
  simp only [adjN] at h
  rcases h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact absurd h1 hw
  · simp only at h1 h2 hw
    subst h1
    simp only [Prod.mk.injEq, true_and]
    omega

def unlift (v : V) : V := (v.1, v.2 - 1)

theorem lift_unlift {v : V} (h : v.2 ≠ 0) : lift (unlift v) = v := by
  rcases v with ⟨r, c⟩
  simp only [lift, unlift, Prod.mk.injEq, true_and]
  simp only at h
  omega

theorem map_lift_unlift {Z : List V} (h : ∀ z ∈ Z, z.2 ≠ 0) : (Z.map unlift).map lift = Z := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id Z]
  apply List.map_congr_left
  intro z hz
  exact lift_unlift (h z hz)

def GapGood (s : St) (k : Fin 3) (r r' : Fin 4) (Y : List V) : Prop :=
  (k = 0 ∧ Y = [] ∧ adjN (r, 0) (r', 0)) ∨ (k = 1 ∧ Y = [] ∧ exitOK s (r, 0) ∧ entryOK s (r', 0)) ∨
  (k = 2 ∧ Y ≠ [] ∧ Y.IsChain adjN ∧ Y.head? = some (r, 0) ∧ Y.getLast? = some (r', 0))

theorem chain_lift {Y : List V} : (Y.map liftT).IsChain (rel s) ↔ Y.IsChain adjN := by
  unfold liftT
  rw [List.isChain_map]
  simp only [rel, adjN_lift]

theorem gap_classify (s : St) (r r' : Fin 4) (A : List Tok) (hA : ∀ t ∈ A, c0 t = false)
    (hch : (some (r, 0) :: (A ++ [some (r', 0)])).IsChain (rel s)) :
    ∃ k Y, GapGood s k r r' Y ∧ A = gapT k Y := by
  rcases A with _ | ⟨t, A'⟩
  · refine ⟨0, [], Or.inl ⟨rfl, rfl, ?_⟩, rfl⟩
    simpa [rel] using hch
  · rw [List.cons_append, List.isChain_cons_cons] at hch
    obtain ⟨h1, h2⟩ := hch
    rcases t with _ | w
    · rcases A' with _ | ⟨t', A''⟩
      · refine ⟨1, [], Or.inr (Or.inl ⟨rfl, rfl, h1, ?_⟩), rfl⟩
        simpa [rel] using h2
      · exfalso
        rw [List.cons_append, List.isChain_cons_cons] at h2
        rcases t' with _ | w'
        · exact h2.1
        · have := hA (some w') (by simp)
          obtain ⟨-, hw'⟩ := h2.1
          rw [hw'] at this
          simp [c0] at this
    · have hw : w.2 ≠ 0 := c0_some_false.mp (hA (some w) List.mem_cons_self)
      have hw1 : w = (r, 1) := adj_zero_up h1 hw
      have h2' : (some w :: A').IsChain (rel s) := by
        have := (chain_mid (L1 := some w :: A') (L2 := []) (x := some (r', 0)) (by simpa using h2))
        exact this.1.left_of_append
      obtain ⟨Z, hZ, hZc⟩ := run_of_chain s w A' hw (fun t ht => hA t (List.mem_cons_of_mem _ ht)) h2'
      have hZall : ∀ z ∈ w :: Z, z.2 ≠ 0 := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hw
        · exact hZc z hz
      refine ⟨2, (w :: Z).map unlift, Or.inr (Or.inr ⟨rfl, by simp, ?_, ?_, ?_⟩), ?_⟩
      · rw [← chain_lift (s := s), map_liftT, map_lift_unlift hZall]
        have : (some w :: A') = (w :: Z).map some := by rw [hZ]; rfl
        rw [← this]
        exact h2'
      · simp [hw1, unlift]
      · have hlast := h2
        rw [hZ] at hlast
        have hne : (w :: Z) ≠ [] := by simp
        have hrel := List.IsChain.rel_getLast_head_of_append (l₁ := (w :: Z).map some)
          (l₂ := [some (r', 0)]) (by simpa using hlast) (by simp) (by simp)
        rw [List.getLast_map] at hrel
        simp only [List.head_cons, rel] at hrel
        have hg := adj_up_zero hrel (hZall _ (List.getLast_mem hne))
        rw [List.getLast?_map, List.getLast?_eq_some_getLast hne, hg]
        simp [unlift]
      · rw [gapT, if_neg (by decide), if_neg (by decide), map_liftT, map_lift_unlift hZall, hZ]
        rfl

theorem tail_classify (s : St) (r : Fin 4) (m : ℕ) (hm : 1 ≤ m) (B : List Tok)
    (hB : ∀ t ∈ B, c0 t = false) (hch : (some (r, 0) :: B).IsChain (rel s))
    (hlast : (some (r, 0) :: B).getLast? = some (some (2, m))) :
    ∃ Y : List V, B = Y.map liftT ∧ Y ≠ [] ∧ Y.IsChain adjN ∧ Y.head? = some (r, 0) ∧
      Y.getLast? = some (2, m - 1) := by
  rcases B with _ | ⟨t, B'⟩
  · simp at hlast
    omega
  · rw [List.isChain_cons_cons] at hch
    obtain ⟨h1, h2⟩ := hch
    rcases t with _ | w
    · exfalso
      rcases B' with _ | ⟨t', B''⟩
      · simp at hlast
      · rw [List.isChain_cons_cons] at h2
        rcases t' with _ | w'
        · exact h2.1
        · have := hB (some w') (by simp)
          obtain ⟨-, hw'⟩ := h2.1
          rw [hw'] at this
          simp [c0] at this
    · have hw : w.2 ≠ 0 := c0_some_false.mp (hB (some w) List.mem_cons_self)
      have hw1 : w = (r, 1) := adj_zero_up h1 hw
      obtain ⟨Z, hZ, hZc⟩ := run_of_chain s w B' hw (fun t ht => hB t (List.mem_cons_of_mem _ ht)) h2
      have hZall : ∀ z ∈ w :: Z, z.2 ≠ 0 := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hw
        · exact hZc z hz
      have hsome : some w :: B' = (w :: Z).map some := by rw [hZ]; rfl
      refine ⟨(w :: Z).map unlift, ?_, by simp, ?_, ?_, ?_⟩
      · rw [map_liftT, map_lift_unlift hZall, ← hsome]
      · rw [← chain_lift (s := s), map_liftT, map_lift_unlift hZall, ← hsome]
        exact h2
      · simp [hw1, unlift]
      · have hne : (w :: Z) ≠ [] := by simp
        have hl : (some (r, 0) :: some w :: B').getLast? = (some w :: B').getLast? := by
          simp
        rw [hl, hsome, List.getLast?_map, List.getLast?_eq_some_getLast hne] at hlast
        simp only [Option.map_some, Option.some.injEq] at hlast
        rw [List.getLast?_map, List.getLast?_eq_some_getLast hne, hlast]
        simp [unlift]

/-! Vertices, outside tokens and a permutation -/

def gapV (k : Fin 3) (Y : List V) : List V := if k = 2 then Y.map lift else []

theorem ro_map_some (L : List V) : (L.map some).reduceOption = L := by
  induction L with
  | nil => rfl
  | cons v L ih => simp [ih]

theorem ro_map_liftT (Y : List V) : (Y.map liftT).reduceOption = Y.map lift := by
  induction Y with
  | nil => rfl
  | cons v Y ih => simp [liftT, ih]

theorem count_none_map_liftT (Y : List V) : (Y.map liftT).count none = 0 :=
  List.count_eq_zero.mpr (by simp [liftT])

theorem ro_gapT (k : Fin 3) (Y : List V) : (gapT k Y).reduceOption = gapV k Y := by
  fin_cases k <;> simp [gapT, gapV, ro_map_liftT]

theorem ro_asm (r1 r2 r3 r4 : Fin 4) (k1 k2 k3 : Fin 3) (Y1 Y2 Y3 Y4 : List V) :
    (asm r1 r2 r3 r4 k1 k2 k3 Y1 Y2 Y3 Y4).reduceOption =
      (r1, 0) :: (gapV k1 Y1 ++ (r2, 0) :: (gapV k2 Y2 ++ (r3, 0) :: (gapV k3 Y3 ++ (r4, 0) ::
        Y4.map lift))) := by
  simp only [asm, List.reduceOption_cons_of_some, List.reduceOption_append, ro_gapT, ro_map_liftT]

theorem count_none_map_some (L : List V) : (L.map some).count none = 0 :=
  List.count_eq_zero.mpr (by simp)

theorem count_none_gapT (k : Fin 3) (Y : List V) : (gapT k Y).count none = oneB k := by
  fin_cases k <;> simp [gapT, oneB, count_none_map_liftT]

theorem count_none_asm (r1 r2 r3 r4 : Fin 4) (k1 k2 k3 : Fin 3) (Y1 Y2 Y3 Y4 : List V) :
    (asm r1 r2 r3 r4 k1 k2 k3 Y1 Y2 Y3 Y4).count none = oneB k1 + oneB k2 + oneB k3 := by
  simp only [asm, List.count_cons, List.count_append, count_none_gapT, count_none_map_liftT]
  simp
  omega

theorem perm_asm {α : Type*} (x1 x2 x3 x4 : α) (A B C D : List α) :
    (x1 :: (A ++ x2 :: (B ++ x3 :: (C ++ x4 :: D)))).Perm
      (x1 :: x2 :: x3 :: x4 :: (A ++ B ++ C ++ D)) := by
  apply List.Perm.cons
  refine List.perm_middle.trans (List.Perm.cons _ ?_)
  rw [← List.append_assoc]
  refine List.perm_middle.trans (List.Perm.cons _ ?_)
  rw [← List.append_assoc]
  exact List.perm_middle

theorem rows_all : ∀ a b c d : Fin 4, [a, b, c, d].Nodup → ∀ r : Fin 4, r ∈ [a, b, c, d] := by
  decide

theorem mem_gapV {k : Fin 3} {Y : List V} {w : V} (h : w ∈ gapV k Y) : ∃ v ∈ Y, w = lift v := by
  unfold gapV at h
  split_ifs at h
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact ⟨v, hv, rfl⟩
  · simp at h

theorem lift_col (v : V) : (lift v).2 ≠ 0 := by simp [lift]

theorem nodup_col0_lift {r1 r2 r3 r4 : Fin 4} {Z : List V} :
    ((r1, 0) :: (r2, 0) :: (r3, 0) :: (r4, 0) :: Z.map lift).Nodup ↔
      [r1, r2, r3, r4].Nodup ∧ Z.Nodup := by
  have e : ((r1, 0) :: (r2, 0) :: (r3, 0) :: (r4, 0) :: Z.map lift : List V) =
      [r1, r2, r3, r4].map (fun r => ((r, 0) : V)) ++ Z.map lift := rfl
  have hinj : Function.Injective (fun r : Fin 4 => ((r, 0) : V)) := fun a b h => by simpa using h
  rw [e, List.nodup_append, List.nodup_map_iff hinj, List.nodup_map_iff lift_injective]
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2, ?_⟩
    intro a ha b hb hab
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hb
    exact lift_col v (by rw [← hab])

theorem cov_lift_iff {r1 r2 r3 r4 : Fin 4} (hr : [r1, r2, r3, r4].Nodup) (Z : List V) (m : ℕ) :
    (∀ w : V, w ∈ (r1, 0) :: (r2, 0) :: (r3, 0) :: (r4, 0) :: Z.map lift ↔ w.2 < m + 1) ↔
      (∀ v : V, v ∈ Z ↔ v.2 < m) := by
  constructor
  · intro h v
    have := h (lift v)
    have hn : lift v ∈ Z.map lift ↔ v ∈ Z := List.mem_map_of_injective lift_injective
    simp only [List.mem_cons, lift, Prod.mk.injEq, Nat.add_one_ne_zero, and_false, false_or] at this
    rw [← hn]
    simp only [lift] at this ⊢
    rw [this]
    omega
  · intro h w
    rcases w with ⟨r, _ | c⟩
    · have := rows_all r1 r2 r3 r4 hr r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      simp only [List.mem_cons, Prod.mk.injEq, and_true, Nat.zero_lt_succ, iff_true]
      rcases this with h1 | h1 | h1 | h1 <;> simp [h1]
    · have hn : ((r, c + 1) : V) ∈ Z.map lift ↔ (r, c) ∈ Z := by
        rw [show ((r, c + 1) : V) = lift (r, c) from rfl]
        exact List.mem_map_of_injective lift_injective
      simp only [List.mem_cons, Prod.mk.injEq, Nat.add_one_ne_zero, and_false, false_or, hn, h]
      omega

/-! Chains of assembled lists -/

theorem chain_glue {α : Type*} {R : α → α → Prop} {L1 L2 : List α} {x : α}
    (h1 : (L1 ++ [x]).IsChain R) (h2 : (x :: L2).IsChain R) : (L1 ++ x :: L2).IsChain R := by
  rw [List.isChain_append] at h1 ⊢
  obtain ⟨h1a, -, h1c⟩ := h1
  refine ⟨h1a, h2, ?_⟩
  intro a ha b hb
  exact h1c a ha b (by simpa using hb)

theorem gap_chain {s : St} {k : Fin 3} {r r' : Fin 4} {Y : List V} (h : GapGood s k r r' Y) :
    (some (r, 0) :: (gapT k Y ++ [some (r', 0)])).IsChain (rel s) := by
  rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, hne, hch, hhd, hlast⟩
  · simpa [gapT, rel] using h
  · simp [gapT, rel, h1, h2]
  · rw [gapT, if_neg (by decide), if_neg (by decide)]
    obtain ⟨y, Y', rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    rw [List.map_cons, List.cons_append, List.isChain_cons_cons]
    refine ⟨by simp [rel, liftT, lift, adjN], ?_⟩
    have hc : ((r, 0) :: Y').IsChain adjN := hch
    have hlast' : ((r, 0) :: Y').getLast (by simp) = (r', 0) := by
      rw [List.getLast?_eq_some_getLast (by simp)] at hlast
      exact Option.some.inj hlast
    rw [← List.cons_append, ← List.map_cons]
    apply List.IsChain.append
    · rw [chain_lift]; exact hc
    · exact List.isChain_singleton _
    · intro a ha b hb
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst hb
      rw [List.getLast?_map, List.getLast?_eq_some_getLast (by simp), hlast'] at ha
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at ha
      subst ha
      simp [rel, liftT, lift, adjN]

theorem tail_chain {s : St} {r : Fin 4} {Y : List V} (hne : Y ≠ []) (hch : Y.IsChain adjN)
    (hhd : Y.head? = some (r, 0)) : (some (r, 0) :: Y.map liftT).IsChain (rel s) := by
  obtain ⟨y, Y', rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.head?_cons, Option.some.injEq] at hhd
  subst hhd
  rw [List.map_cons, List.isChain_cons_cons]
  exact ⟨by simp [rel, liftT, lift, adjN], chain_lift.mpr hch⟩

theorem asm_chain {s : St} {r1 r2 r3 r4 : Fin 4} {k1 k2 k3 : Fin 3} {Y1 Y2 Y3 Y4 : List V}
    (g1 : GapGood s k1 r1 r2 Y1) (g2 : GapGood s k2 r2 r3 Y2) (g3 : GapGood s k3 r3 r4 Y3)
    (hne : Y4 ≠ []) (hch : Y4.IsChain adjN) (hhd : Y4.head? = some (r4, 0)) :
    (asm r1 r2 r3 r4 k1 k2 k3 Y1 Y2 Y3 Y4).IsChain (rel s) := by
  unfold asm
  have c1 := gap_chain g1
  have c2 := gap_chain g2
  have c3 := gap_chain g3
  have c4 := tail_chain (s := s) hne hch hhd
  rw [← List.cons_append] at c1 c2 c3 ⊢
  refine chain_glue c1 ?_
  rw [← List.cons_append]
  refine chain_glue c2 ?_
  rw [← List.cons_append]
  exact chain_glue c3 c4

/-! The decomposition of a list of width m + 1 -/

theorem getLast?_append_cons {α : Type*} (l l' : List α) (x : α) :
    (l ++ x :: l').getLast? = (x :: l').getLast? := by
  rw [List.getLast?_append, List.getLast?_eq_some_getLast (List.cons_ne_nil x l')]
  rfl

theorem decomp {s : St} {m : ℕ} (hm : 1 ≤ m) {T : List Tok} (hT : T ∈ Config s (m + 1)) :
    ∃ r2 r3 r4 : Fin 4, ∃ k1 k2 k3 : Fin 3, ∃ Y1 Y2 Y3 Y4 : List V,
      T = asm (stA s) r2 r3 r4 k1 k2 k3 Y1 Y2 Y3 Y4 ∧ [stA s, r2, r3, r4].Nodup ∧
      GapGood s k1 (stA s) r2 Y1 ∧ GapGood s k2 r2 r3 Y2 ∧ GapGood s k3 r3 r4 Y3 ∧
      Y4 ≠ [] ∧ Y4.IsChain adjN ∧ Y4.head? = some (r4, 0) ∧ Y4.getLast? = some (2, m - 1) := by
  obtain ⟨r2, r3, r4, hnd, hF⟩ := four_c0 hT
  obtain ⟨A0, A1, A2, A3, A4, hTe, h0, h1, h2, h3, h4⟩ := split4 hF
  obtain ⟨-, -, hch, hhd, hlast, -⟩ := hT
  have hA0 : A0 = [] := by
    rcases A0 with _ | ⟨t, A0'⟩
    · rfl
    · exfalso
      rw [hTe] at hhd
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhd
      have := h0 t List.mem_cons_self
      rw [hhd] at this
      simp [c0] at this
  subst hA0
  rw [List.nil_append] at hTe
  subst hTe
  obtain ⟨cc1, rest1⟩ := chain_mid (L1 := some (stA s, 0) :: A1) (x := some (r2, 0)) hch
  obtain ⟨cc2, rest2⟩ := chain_mid (L1 := some (r2, 0) :: A2) (x := some (r3, 0)) rest1
  obtain ⟨cc3, rest3⟩ := chain_mid (L1 := some (r3, 0) :: A3) (x := some (r4, 0)) rest2
  obtain ⟨k1, Y1, g1, e1⟩ := gap_classify s (stA s) r2 A1 h1 cc1
  obtain ⟨k2, Y2, g2, e2⟩ := gap_classify s r2 r3 A2 h2 cc2
  obtain ⟨k3, Y3, g3, e3⟩ := gap_classify s r3 r4 A3 h3 cc3
  have hlast' : (some (r4, 0) :: A4).getLast? = some (some (2, m)) := by
    have := hlast
    rw [show some (stA s, 0) :: (A1 ++ some (r2, 0) :: (A2 ++ some (r3, 0) :: (A3 ++ some (r4, 0) :: A4)))
      = (some (stA s, 0) :: A1 ++ some (r2, 0) :: A2 ++ some (r3, 0) :: A3) ++ some (r4, 0) :: A4 by
        simp] at this
    rw [getLast?_append_cons] at this
    rw [this]
    simp
  obtain ⟨Y4, e4, hne4, hch4, hhd4, hl4⟩ := tail_classify s r4 m hm A4 h4 rest3 hlast'
  refine ⟨r2, r3, r4, k1, k2, k3, Y1, Y2, Y3, Y4, ?_, hnd, g1, g2, g3, hne4, hch4, hhd4, hl4⟩
  rw [e1, e2, e3, e4]
  rfl

/-! Validity of the skeleton of a decomposed list -/

theorem cadjP_of_adjN {r r' : Fin 4} (h : adjN (r, 0) (r', 0)) : cadjP r r' := by
  simp only [adjN] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact h
  · simp at h

theorem adjN_of_cadjP {r r' : Fin 4} (h : cadjP r r') : adjN (r, 0) (r', 0) := Or.inl ⟨rfl, h⟩

theorem gapP_of_good {s : St} {k : Fin 3} {r r' : Fin 4} {Y : List V} (h : GapGood s k r r' Y) :
    GapP s k r r' := by
  rcases h with ⟨rfl, -, h⟩ | ⟨rfl, -, ⟨h1, h2⟩, ⟨-, h4⟩⟩ | ⟨rfl, -⟩
  · exact ⟨fun _ => cadjP_of_adjN h, fun h' => absurd h' (by decide)⟩
  · refine ⟨fun h' => absurd h' (by decide), fun _ => ⟨h1, ?_, ?_⟩⟩
    · simpa using h2
    · simpa using h4
  · exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' (by decide)⟩

theorem good_of_gapP {s : St} {k : Fin 3} {r r' : Fin 4} (h : GapP s k r r') (hk : k ≠ 2) :
    GapGood s k r r' [] := by
  obtain ⟨h0, h1⟩ := h
  fin_cases k
  · exact Or.inl ⟨rfl, rfl, adjN_of_cadjP (h0 rfl)⟩
  · obtain ⟨ht, hx, hy⟩ := h1 rfl
    exact Or.inr (Or.inl ⟨rfl, rfl, ⟨ht, by rw [hx]⟩, ⟨ht, by rw [hy]⟩⟩)
  · exact absurd rfl hk

theorem gapV_eq {s : St} {k : Fin 3} {r r' : Fin 4} {Y : List V} (h : GapGood s k r r' Y) :
    gapV k Y = Y.map lift := by
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, -⟩ <;> simp [gapV]

theorem good_mem_last {s : St} {r r' : Fin 4} {Y : List V} (h : GapGood s 2 r r' Y) : (r', 0) ∈ Y := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, -, hl⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact List.mem_of_mem_getLast? hl

theorem good_mem_head {s : St} {r r' : Fin 4} {Y : List V} (h : GapGood s 2 r r' Y) : (r, 0) ∈ Y := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, hh, -⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact List.mem_of_mem_head? hh

theorem asm_ro_perm {s : St} {r1 r2 r3 r4 : Fin 4} {k1 k2 k3 : Fin 3} {Y1 Y2 Y3 Y4 : List V}
    (g1 : GapGood s k1 r1 r2 Y1) (g2 : GapGood s k2 r2 r3 Y2) (g3 : GapGood s k3 r3 r4 Y3) :
    (asm r1 r2 r3 r4 k1 k2 k3 Y1 Y2 Y3 Y4).reduceOption.Perm
      ((r1, 0) :: (r2, 0) :: (r3, 0) :: (r4, 0) :: (Y1 ++ Y2 ++ Y3 ++ Y4).map lift) := by
  rw [ro_asm, gapV_eq g1, gapV_eq g2, gapV_eq g3]
  simp only [List.map_append]
  exact perm_asm _ _ _ _ _ _ _ _

theorem noGG {Y1 Y2 : List V} {r1 r2 r3 : Fin 4} {s : St} (g1 : GapGood s 2 r1 r2 Y1)
    (g2 : GapGood s 2 r2 r3 Y2) (h : (Y1 ++ Y2).Nodup) : False := by
  have := List.disjoint_of_nodup_append h (good_mem_last g1) (good_mem_head g2)
  exact this

theorem noG4 {Y3 Y4 : List V} {r3 r4 : Fin 4} {s : St} (g3 : GapGood s 2 r3 r4 Y3)
    (hhd : Y4.head? = some (r4, 0)) (h : (Y3 ++ Y4).Nodup) : False :=
  List.disjoint_of_nodup_append h (good_mem_last g3) (List.mem_of_mem_head? hhd)

theorem valid_of_decomp {s : St} {m : ℕ} {r2 r3 r4 : Fin 4} {k1 k2 k3 : Fin 3}
    {Y1 Y2 Y3 Y4 : List V} (hT : asm (stA s) r2 r3 r4 k1 k2 k3 Y1 Y2 Y3 Y4 ∈ Config s (m + 1))
    (hnd : [stA s, r2, r3, r4].Nodup) (g1 : GapGood s k1 (stA s) r2 Y1)
    (g2 : GapGood s k2 r2 r3 Y2) (g3 : GapGood s k3 r3 r4 Y3) (hhd4 : Y4.head? = some (r4, 0)) :
    ValidP s (r2, r3, r4, k1, k2, k3) := by
  obtain ⟨hnd0, -, -, -, -, hcnt⟩ := hT
  have hZ := (nodup_col0_lift.mp ((asm_ro_perm g1 g2 g3).nodup_iff.mp hnd0)).2
  rw [count_none_asm] at hcnt
  refine ⟨hnd, gapP_of_good g1, gapP_of_good g2, gapP_of_good g3, hcnt, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    subst h1; subst h2
    exact noGG g1 g2 (hZ.sublist (by simp [List.append_assoc]))
  · rintro ⟨h2, h3⟩
    subst h2; subst h3
    exact noGG g2 g3 (hZ.sublist (by simp [List.append_assoc]))
  · intro h3
    subst h3
    exact noG4 g3 hhd4 (hZ.sublist (by simp [List.append_assoc]))

/-! Lists of the smaller strip -/

theorem chain_map_some {s : St} {Y : List V} : (Y.map some).IsChain (rel s) ↔ Y.IsChain adjN := by
  rw [List.isChain_map]
  rfl

theorem tri_mem {m : ℕ} {a x y : Fin 4} {Y Y4 : List V} (hnd : (Y ++ Y4).Nodup)
    (hcov : ∀ v : V, v ∈ Y ++ Y4 ↔ v.2 < m) (hne : Y ≠ []) (hch : Y.IsChain adjN)
    (hhd : Y.head? = some (a, 0)) (hl : Y.getLast? = some (x, 0)) (hne4 : Y4 ≠ [])
    (hch4 : Y4.IsChain adjN) (hhd4 : Y4.head? = some (y, 0)) (hl4 : Y4.getLast? = some (2, m - 1)) :
    (Y.map some ++ none :: Y4.map some) ∈ Config (.inr (a, x, y)) m := by
  have hro : (Y.map some ++ none :: Y4.map some).reduceOption = Y ++ Y4 := by
    simp [List.reduceOption_append, ro_map_some]
  obtain ⟨y0, Y4', rfl⟩ := List.exists_cons_of_ne_nil hne4
  simp only [List.head?_cons, Option.some.injEq] at hhd4
  subst hhd4
  refine ⟨by rw [hro]; exact hnd, by rw [hro]; exact hcov, ?_, ?_, ?_, ?_⟩
  · apply List.IsChain.append
    · exact chain_map_some.mpr hch
    · rw [List.map_cons, List.isChain_cons_cons]
      refine ⟨⟨rfl, rfl⟩, ?_⟩
      rw [← List.map_cons]
      exact chain_map_some.mpr hch4
    · intro u hu w hw
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
      subst hw
      rw [List.getLast?_map, hl] at hu
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hu
      subst hu
      exact ⟨rfl, rfl⟩
  · obtain ⟨y1, Y', rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.head?_cons, Option.some.injEq] at hhd
    simp [hhd, stA]
  · rw [getLast?_append_cons, List.map_cons, List.getLast?_cons_cons, ← List.map_cons,
      List.getLast?_map, hl4]
    rfl
  · simp [count_none_map_some]
    rfl

theorem single_mem {m : ℕ} {y : Fin 4} {Y4 : List V} (hnd : Y4.Nodup)
    (hcov : ∀ v : V, v ∈ Y4 ↔ v.2 < m) (hne4 : Y4 ≠ []) (hch4 : Y4.IsChain adjN)
    (hhd4 : Y4.head? = some (y, 0)) (hl4 : Y4.getLast? = some (2, m - 1)) :
    Y4.map some ∈ Config (.inl y) m := by
  refine ⟨by rw [ro_map_some]; exact hnd, by rw [ro_map_some]; exact hcov,
    chain_map_some.mpr hch4, ?_, ?_, ?_⟩
  · rw [List.head?_map, hhd4]
    rfl
  · rw [List.getLast?_map, hl4]
    rfl
  · rw [count_none_map_some]
    rfl

def pre (T : List Tok) : List V := (T.takeWhile (fun t => t.isSome)).reduceOption

def post (T : List Tok) : List V := ((T.dropWhile (fun t => t.isSome)).drop 1).reduceOption

theorem pre_cons_some (v : V) (L : List Tok) : pre (some v :: L) = v :: pre L := rfl

theorem post_cons_some (v : V) (L : List Tok) : post (some v :: L) = post L := rfl

theorem pre_none (L : List Tok) : pre (none :: L) = [] := rfl

theorem post_none (L : List Tok) : post (none :: L) = L.reduceOption := rfl

theorem pre_post (Y Z : List V) : pre (Y.map some ++ none :: Z.map some) = Y ∧
    post (Y.map some ++ none :: Z.map some) = Z := by
  induction Y with
  | nil => exact ⟨pre_none _, by rw [List.map_nil, List.nil_append, post_none, ro_map_some]⟩
  | cons v Y ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [List.map_cons, List.cons_append, pre_cons_some, post_cons_some, h1, h2]
    exact ⟨rfl, rfl⟩

theorem split_star {T : List Tok} (h : T.count none = 1) :
    T = (pre T).map some ++ none :: (post T).map some := by
  induction T with
  | nil => simp at h
  | cons t T ih =>
    rcases t with _ | v
    · have h0 : T.count none = 0 := by simpa using h
      have hT : T = T.reduceOption.map some := eq_map_some_of T (fun t ht hn => by
        subst hn
        exact (List.count_pos_iff.mpr ht).ne' h0)
      rw [pre_none, post_none, List.map_nil, List.nil_append]
      exact congrArg (List.cons none) hT
    · have h1 : T.count none = 1 := by simpa using h
      have := ih h1
      rw [pre_cons_some, post_cons_some, List.map_cons, List.cons_append]
      exact congrArg (List.cons (some v)) this

theorem tri_extract {m : ℕ} {a x y : Fin 4} {T : List Tok} (hT : T ∈ Config (.inr (a, x, y)) m) :
    T = (pre T).map some ++ none :: (post T).map some ∧ (pre T ++ post T).Nodup ∧
      (∀ v : V, v ∈ pre T ++ post T ↔ v.2 < m) ∧ pre T ≠ [] ∧ (pre T).IsChain adjN ∧
      (pre T).head? = some (a, 0) ∧ (pre T).getLast? = some (x, 0) ∧ post T ≠ [] ∧
      (post T).IsChain adjN ∧ (post T).head? = some (y, 0) ∧
      (post T).getLast? = some (2, m - 1) := by
  obtain ⟨hnd, hcov, hch, hhd, hl, hcnt⟩ := hT
  have he := split_star hcnt
  set Y := pre T
  set Z := post T
  have hro : T.reduceOption = Y ++ Z := by
    rw [he]
    simp [List.reduceOption_append, ro_map_some]
  rw [he] at hch hhd hl
  have hYne : Y ≠ [] := by
    intro h0
    rw [h0] at hhd
    simp at hhd
  have hZne : Z ≠ [] := by
    intro h0
    rw [h0] at hl
    simp at hl
  obtain ⟨c1, c2, c3⟩ := List.isChain_append.mp hch
  obtain ⟨z0, Z', hz⟩ := List.exists_cons_of_ne_nil hZne
  rw [hz, List.map_cons, List.isChain_cons_cons] at c2
  refine ⟨he, hro ▸ hnd, fun v => hro ▸ hcov v, hYne, chain_map_some.mp c1, ?_, ?_, hZne, ?_, ?_, ?_⟩
  · obtain ⟨y1, Y', hy⟩ := List.exists_cons_of_ne_nil hYne
    rw [hy] at hhd ⊢
    simp [stA] at hhd ⊢
    exact hhd
  · have hlast : some (Y.getLast hYne) ∈ (Y.map some).getLast? := by
      rw [List.getLast?_map, List.getLast?_eq_some_getLast hYne]
      rfl
    have := c3 _ hlast none (by simp)
    rw [List.getLast?_eq_some_getLast hYne, this.2]
    rfl
  · rw [hz]
    exact chain_map_some.mp (by rw [List.map_cons]; exact c2.2)
  · rw [hz]
    have := c2.1
    rw [this.2]
    rfl
  · rw [getLast?_append_cons, hz, List.map_cons, List.getLast?_cons_cons, ← List.map_cons,
      List.getLast?_map] at hl
    rw [hz]
    cases h' : (z0 :: Z').getLast? with
    | none => rw [h'] at hl; simp at hl
    | some w =>
      rw [h'] at hl
      simp only [Option.map_some, Option.some.injEq] at hl
      rw [hl]

theorem single_extract {m : ℕ} {y : Fin 4} {T : List Tok} (hT : T ∈ Config (.inl y) m) :
    T = T.reduceOption.map some ∧ T.reduceOption.Nodup ∧ (∀ v : V, v ∈ T.reduceOption ↔ v.2 < m) ∧
      T.reduceOption ≠ [] ∧ T.reduceOption.IsChain adjN ∧ T.reduceOption.head? = some (y, 0) ∧
      T.reduceOption.getLast? = some (2, m - 1) := by
  obtain ⟨hnd, hcov, hch, hhd, hl, hcnt⟩ := hT
  have he : T = T.reduceOption.map some := eq_map_some_of T (fun t ht hn => by
    subst hn
    exact (List.count_pos_iff.mpr ht).ne' hcnt)
  rw [he] at hch hhd hl
  refine ⟨he, hnd, hcov, ?_, chain_map_some.mp hch, ?_, ?_⟩
  · intro h0
    rw [h0] at hhd
    simp at hhd
  · rw [List.head?_map] at hhd
    cases h' : T.reduceOption.head? with
    | none => rw [h'] at hhd; simp at hhd
    | some w => rw [h'] at hhd; simpa [stA] using hhd
  · rw [List.getLast?_map] at hl
    cases h' : T.reduceOption.getLast? with
    | none => rw [h'] at hl; simp at hl
    | some w => rw [h'] at hl; simpa using hl

/-! Reassembly from the smaller strip -/

theorem good_nil {s : St} {k : Fin 3} {r r' : Fin 4} {Y : List V} (h : GapGood s k r r' Y)
    (hk : k ≠ 2) : Y = [] := by
  rcases h with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
  · exact h
  · exact h
  · exact absurd h hk

theorem good_two {s : St} {r r' : Fin 4} {Y : List V} (h : GapGood s 2 r r' Y) :
    Y ≠ [] ∧ Y.IsChain adjN ∧ Y.head? = some (r, 0) ∧ Y.getLast? = some (r', 0) := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact h

def ins (s : St) (σ : Sk) (T : List Tok) : List Tok :=
  asm (stA s) σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2.1 σ.2.2.2.2.2
    (if σ.2.2.2.1 = 2 then pre T else []) (if σ.2.2.2.1 ≠ 2 ∧ σ.2.2.2.2.1 = 2 then pre T else []) []
    (if σ.2.2.2.1 = 2 ∨ σ.2.2.2.2.1 = 2 then post T else T.reduceOption)

theorem asm_getLast {r1 r2 r3 r4 : Fin 4} {k1 k2 k3 : Fin 3} {Y1 Y2 Y3 Y4 : List V} {m : ℕ}
    (hne : Y4 ≠ []) (hl : Y4.getLast? = some (2, m - 1)) (hm : 1 ≤ m) :
    (asm r1 r2 r3 r4 k1 k2 k3 Y1 Y2 Y3 Y4).getLast? = some (some (2, m + 1 - 1)) := by
  have e : asm r1 r2 r3 r4 k1 k2 k3 Y1 Y2 Y3 Y4 =
      (some (r1, 0) :: gapT k1 Y1 ++ some (r2, 0) :: gapT k2 Y2 ++ some (r3, 0) :: gapT k3 Y3) ++
        some (r4, 0) :: Y4.map liftT := by
    simp [asm]
  rw [e, getLast?_append_cons]
  obtain ⟨y, Y', rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.map_cons, List.getLast?_cons_cons, ← List.map_cons, List.getLast?_map, hl]
  simp only [Option.map_some, liftT, lift, Option.some.injEq]
  congr 2
  omega

theorem asm_mem {s : St} {m : ℕ} (hm : 1 ≤ m) {r2 r3 r4 : Fin 4} {k1 k2 k3 : Fin 3}
    {Y1 Y2 Y3 Y4 : List V} (hnd : [stA s, r2, r3, r4].Nodup) (g1 : GapGood s k1 (stA s) r2 Y1)
    (g2 : GapGood s k2 r2 r3 Y2) (g3 : GapGood s k3 r3 r4 Y3) (hne4 : Y4 ≠ [])
    (hch4 : Y4.IsChain adjN) (hhd4 : Y4.head? = some (r4, 0)) (hl4 : Y4.getLast? = some (2, m - 1))
    (hZ : (Y1 ++ Y2 ++ Y3 ++ Y4).Nodup) (hcov : ∀ v : V, v ∈ Y1 ++ Y2 ++ Y3 ++ Y4 ↔ v.2 < m)
    (hcnt : oneB k1 + oneB k2 + oneB k3 = nStar s) :
    asm (stA s) r2 r3 r4 k1 k2 k3 Y1 Y2 Y3 Y4 ∈ Config s (m + 1) := by
  have hperm := asm_ro_perm (Y4 := Y4) g1 g2 g3
  refine ⟨hperm.nodup_iff.mpr (nodup_col0_lift.mpr ⟨hnd, hZ⟩), ?_, asm_chain g1 g2 g3 hne4 hch4 hhd4,
    rfl, asm_getLast hne4 hl4 hm, by rw [count_none_asm]; exact hcnt⟩
  intro w
  rw [hperm.mem_iff]
  exact (cov_lift_iff hnd _ m).mpr hcov w

theorem forward {s : St} {m : ℕ} (hm : 1 ≤ m) {T : List Tok} (hT : T ∈ Config s (m + 1)) :
    ∃ σ : Sk, ValidP s σ ∧ ∃ T' ∈ Config (tOf s σ) m, ins s σ T' = T := by
  obtain ⟨r2, r3, r4, k1, k2, k3, Y1, Y2, Y3, Y4, rfl, hnd, g1, g2, g3, hne4, hch4, hhd4, hl4⟩ :=
    decomp hm hT
  have hv := valid_of_decomp hT hnd g1 g2 g3 hhd4
  obtain ⟨hnd0, hcov0, -, -, -, -⟩ := hT
  have hperm := asm_ro_perm (Y4 := Y4) g1 g2 g3
  have hZ := (nodup_col0_lift.mp (hperm.nodup_iff.mp hnd0)).2
  have hcovZ : ∀ v : V, v ∈ Y1 ++ Y2 ++ Y3 ++ Y4 ↔ v.2 < m :=
    (cov_lift_iff hnd _ m).mp (fun w => by rw [← hperm.mem_iff]; exact hcov0 w)
  refine ⟨(r2, r3, r4, k1, k2, k3), hv, ?_⟩
  obtain ⟨-, -, -, -, -, hG12, hG23, hG3⟩ := hv
  have hY3 : Y3 = [] := good_nil g3 hG3
  subst hY3
  by_cases h1 : k1 = 2
  · have h2 : k2 ≠ 2 := fun h => hG12 ⟨h1, h⟩
    have hY2 : Y2 = [] := good_nil g2 h2
    subst hY2
    subst h1
    obtain ⟨hne1, hch1, hhd1, hl1⟩ := good_two g1
    refine ⟨Y1.map some ++ none :: Y4.map some, ?_, ?_⟩
    · have ht : tOf s (r2, r3, r4, 2, k2, k3) = .inr (stA s, r2, r4) := if_pos rfl
      rw [ht]
      exact tri_mem (by simpa using hZ) (by simpa using hcovZ) hne1 hch1 hhd1 hl1 hne4 hch4 hhd4 hl4
    · simp only [ins, if_true, true_or, ne_eq, not_true_eq_false, false_and, if_false]
      rw [(pre_post Y1 Y4).1, (pre_post Y1 Y4).2]
  · have hY1 : Y1 = [] := good_nil g1 h1
    subst hY1
    by_cases h2 : k2 = 2
    · subst h2
      obtain ⟨hne2, hch2, hhd2, hl2⟩ := good_two g2
      refine ⟨Y2.map some ++ none :: Y4.map some, ?_, ?_⟩
      · have ht : tOf s (r2, r3, r4, k1, 2, k3) = .inr (r2, r3, r4) := by
          simp [tOf, h1]
        rw [ht]
        exact tri_mem (by simpa using hZ) (by simpa using hcovZ) hne2 hch2 hhd2 hl2 hne4 hch4 hhd4 hl4
      · simp only [ins, h1, if_false, ne_eq, not_false_eq_true, true_and, if_true, or_true]
        rw [(pre_post Y2 Y4).1, (pre_post Y2 Y4).2]
    · have hY2 : Y2 = [] := good_nil g2 h2
      subst hY2
      refine ⟨Y4.map some, ?_, ?_⟩
      · have ht : tOf s (r2, r3, r4, k1, k2, k3) = .inl r4 := by
          simp [tOf, h1, h2]
        rw [ht]
        exact single_mem (by simpa using hZ) (by simpa using hcovZ) hne4 hch4 hhd4 hl4
      · simp only [ins, h1, h2, if_false, ne_eq, not_false_eq_true, true_and, or_self, and_false]
        rw [ro_map_some]

theorem backward {s : St} {m : ℕ} (hm : 1 ≤ m) {σ : Sk} (hv : ValidP s σ) {T' : List Tok}
    (hT' : T' ∈ Config (tOf s σ) m) : ins s σ T' ∈ Config s (m + 1) := by
  obtain ⟨r2, r3, r4, k1, k2, k3⟩ := σ
  obtain ⟨hnd, gp1, gp2, gp3, hcnt, hG12, hG23, hG3⟩ := hv
  have g3 : GapGood s k3 r3 r4 [] := good_of_gapP gp3 hG3
  by_cases h1 : k1 = 2
  · have h2 : k2 ≠ 2 := fun h => hG12 ⟨h1, h⟩
    subst h1
    have ht : tOf s (r2, r3, r4, 2, k2, k3) = .inr (stA s, r2, r4) := if_pos rfl
    rw [ht] at hT'
    obtain ⟨-, hnd', hcov', hne1, hch1, hhd1, hl1, hne4, hch4, hhd4, hl4⟩ := tri_extract hT'
    have g1 : GapGood s 2 (stA s) r2 (pre T') := Or.inr (Or.inr ⟨rfl, hne1, hch1, hhd1, hl1⟩)
    have g2 : GapGood s k2 r2 r3 [] := good_of_gapP gp2 h2
    have e : ins s (r2, r3, r4, 2, k2, k3) T' = asm (stA s) r2 r3 r4 2 k2 k3 (pre T') [] [] (post T') := by
      simp [ins]
    rw [e]
    exact asm_mem hm hnd g1 g2 g3 hne4 hch4 hhd4 hl4 (by simpa using hnd') (by simpa using hcov') hcnt
  · by_cases h2 : k2 = 2
    · subst h2
      have ht : tOf s (r2, r3, r4, k1, 2, k3) = .inr (r2, r3, r4) := by simp [tOf, h1]
      rw [ht] at hT'
      obtain ⟨-, hnd', hcov', hne2, hch2, hhd2, hl2, hne4, hch4, hhd4, hl4⟩ := tri_extract hT'
      have g1 : GapGood s k1 (stA s) r2 [] := good_of_gapP gp1 h1
      have g2 : GapGood s 2 r2 r3 (pre T') := Or.inr (Or.inr ⟨rfl, hne2, hch2, hhd2, hl2⟩)
      have e : ins s (r2, r3, r4, k1, 2, k3) T' = asm (stA s) r2 r3 r4 k1 2 k3 [] (pre T') [] (post T') := by
        simp [ins, h1]
      rw [e]
      exact asm_mem hm hnd g1 g2 g3 hne4 hch4 hhd4 hl4 (by simpa using hnd') (by simpa using hcov') hcnt
    · have ht : tOf s (r2, r3, r4, k1, k2, k3) = .inl r4 := by simp [tOf, h1, h2]
      rw [ht] at hT'
      obtain ⟨-, hnd', hcov', hne4, hch4, hhd4, hl4⟩ := single_extract hT'
      have g1 : GapGood s k1 (stA s) r2 [] := good_of_gapP gp1 h1
      have g2 : GapGood s k2 r2 r3 [] := good_of_gapP gp2 h2
      have e : ins s (r2, r3, r4, k1, k2, k3) T' =
          asm (stA s) r2 r3 r4 k1 k2 k3 [] [] [] T'.reduceOption := by
        simp [ins, h1, h2]
      rw [e]
      exact asm_mem hm hnd g1 g2 g3 hne4 hch4 hhd4 hl4 (by simpa using hnd') (by simpa using hcov') hcnt

/-! Uniqueness of the reassembly -/

theorem gapT_no_c0 (k : Fin 3) (Y : List V) : ∀ t ∈ gapT k Y, c0 t = false := by
  intro t ht
  fin_cases k
  · simp [gapT] at ht
  · simp [gapT] at ht
    subst ht
    rfl
  · simp only [gapT, Fin.reduceFinMk, Fin.isValue] at ht
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ht
    simp [liftT, lift, c0]

theorem cut_unique : ∀ (L1 L1' : List Tok) (c c' : Tok) (L2 L2' : List Tok),
    (∀ t ∈ L1, c0 t = false) → (∀ t ∈ L1', c0 t = false) → c0 c = true → c0 c' = true →
    L1 ++ c :: L2 = L1' ++ c' :: L2' → L1 = L1' ∧ c = c' ∧ L2 = L2'
  | [], [], c, c', L2, L2', _, _, _, _, h => by
    simp only [List.nil_append, List.cons.injEq] at h
    exact ⟨rfl, h.1, h.2⟩
  | [], t' :: L1', c, c', L2, L2', _, h1', hc, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    have := h1' t' List.mem_cons_self
    rw [← h.1, hc] at this
    exact absurd this (by decide)
  | t :: L1, [], c, c', L2, L2', h1, _, _, hc', h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    have := h1 t List.mem_cons_self
    rw [h.1, hc'] at this
    exact absurd this (by decide)
  | t :: L1, t' :: L1', c, c', L2, L2', h1, h1', hc, hc', h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨e1, e2, e3⟩ := cut_unique L1 L1' c c' L2 L2' (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      (fun x hx => h1' x (List.mem_cons_of_mem _ hx)) hc hc' h.2
    exact ⟨by rw [h.1, e1], e2, e3⟩

theorem liftT_injective : Function.Injective liftT := by
  intro a b h
  exact lift_injective (Option.some.inj h)

theorem gapT_inj {k k' : Fin 3} {Y Y' : List V} (h : gapT k Y = gapT k' Y')
    (hY : k = 2 → Y ≠ []) (hY' : k' = 2 → Y' ≠ []) : k = k' ∧ (k = 2 → Y = Y') := by
  fin_cases k <;> fin_cases k'
  · exact ⟨rfl, fun h => absurd h (by decide)⟩
  · simp [gapT] at h
  · exfalso
    have hne := hY' rfl
    simp only [gapT, Fin.isValue] at h
    simp only [Fin.reduceFinMk, Fin.isValue, reduceCtorEq, if_false, if_true] at h
    obtain ⟨y, Y'', rfl⟩ := List.exists_cons_of_ne_nil hne
    simp at h
  · simp [gapT] at h
  · exact ⟨rfl, fun h => absurd h (by decide)⟩
  · exfalso
    have hne := hY' rfl
    simp only [gapT] at h
    simp only [Fin.reduceFinMk, Fin.isValue, reduceCtorEq, if_false, if_true] at h
    obtain ⟨y, Y'', rfl⟩ := List.exists_cons_of_ne_nil hne
    simp [liftT] at h
  · exfalso
    have hne := hY rfl
    simp only [gapT] at h
    simp only [Fin.reduceFinMk, Fin.isValue, reduceCtorEq, if_false, if_true] at h
    obtain ⟨y, Y'', rfl⟩ := List.exists_cons_of_ne_nil hne
    simp at h
  · exfalso
    have hne := hY rfl
    simp only [gapT] at h
    simp only [Fin.reduceFinMk, Fin.isValue, reduceCtorEq, if_false, if_true] at h
    obtain ⟨y, Y'', rfl⟩ := List.exists_cons_of_ne_nil hne
    simp [liftT] at h
  · refine ⟨rfl, fun _ => ?_⟩
    simp only [gapT] at h
    simp only [Fin.reduceFinMk, Fin.isValue, reduceCtorEq, if_false] at h
    exact List.map_injective_iff.mpr liftT_injective h

theorem asm_inj {r1 r2 r3 r4 r2' r3' r4' : Fin 4} {k1 k2 k3 k1' k2' k3' : Fin 3}
    {Y1 Y2 Y3 Y4 Y1' Y2' Y3' Y4' : List V}
    (h : asm r1 r2 r3 r4 k1 k2 k3 Y1 Y2 Y3 Y4 = asm r1 r2' r3' r4' k1' k2' k3' Y1' Y2' Y3' Y4')
    (p1 : k1 = 2 → Y1 ≠ []) (p2 : k2 = 2 → Y2 ≠ []) (p3 : k3 = 2 → Y3 ≠ [])
    (p1' : k1' = 2 → Y1' ≠ []) (p2' : k2' = 2 → Y2' ≠ []) (p3' : k3' = 2 → Y3' ≠ []) :
    r2 = r2' ∧ r3 = r3' ∧ r4 = r4' ∧ k1 = k1' ∧ k2 = k2' ∧ k3 = k3' ∧ (k1 = 2 → Y1 = Y1') ∧
      (k2 = 2 → Y2 = Y2') ∧ (k3 = 2 → Y3 = Y3') ∧ Y4 = Y4' := by
  simp only [asm, List.cons.injEq, true_and] at h
  obtain ⟨e1, e2, e3⟩ := cut_unique _ _ _ _ _ _ (gapT_no_c0 k1 Y1) (gapT_no_c0 k1' Y1') rfl rfl h
  obtain ⟨f1, f2, f3⟩ := cut_unique _ _ _ _ _ _ (gapT_no_c0 k2 Y2) (gapT_no_c0 k2' Y2') rfl rfl e3
  obtain ⟨g1, g2, g3⟩ := cut_unique _ _ _ _ _ _ (gapT_no_c0 k3 Y3) (gapT_no_c0 k3' Y3') rfl rfl f3
  obtain ⟨q1, q1'⟩ := gapT_inj e1 p1 p1'
  obtain ⟨q2, q2'⟩ := gapT_inj f1 p2 p2'
  obtain ⟨q3, q3'⟩ := gapT_inj g1 p3 p3'
  simp only [Option.some.injEq, Prod.mk.injEq, and_true] at e2 f2 g2
  exact ⟨e2, f2, g2, q1, q2, q3, q1', q2', q3', List.map_injective_iff.mpr liftT_injective g3⟩

theorem pre_ne {m : ℕ} {a x y : Fin 4} {T : List Tok} (hT : T ∈ Config (.inr (a, x, y)) m) :
    pre T ≠ [] := (tri_extract hT).2.2.2.1

theorem ins_inj {s : St} {m : ℕ} {σ τ : Sk} (hv : ValidP s σ) (hw : ValidP s τ) {T' T'' : List Tok}
    (h1 : T' ∈ Config (tOf s σ) m) (h2 : T'' ∈ Config (tOf s τ) m)
    (he : ins s σ T' = ins s τ T'') : σ = τ ∧ T' = T'' := by
  obtain ⟨r2, r3, r4, k1, k2, k3⟩ := σ
  obtain ⟨r2', r3', r4', k1', k2', k3'⟩ := τ
  obtain ⟨-, -, -, -, -, hG12, -, hG3⟩ := hv
  obtain ⟨-, -, -, -, -, hG12', -, hG3'⟩ := hw
  have prop : ∀ {k1 k2 k3 : Fin 3} {r2 r3 r4 : Fin 4} {T : List Tok}, ¬ (k1 = 2 ∧ k2 = 2) →
      k3 ≠ 2 → T ∈ Config (tOf s (r2, r3, r4, k1, k2, k3)) m →
      (k1 = 2 → (if k1 = 2 then pre T else []) ≠ []) ∧
      (k2 = 2 → (if k1 ≠ 2 ∧ k2 = 2 then pre T else []) ≠ []) ∧ (k3 = 2 → ([] : List V) ≠ []) := by
    intro k1 k2 k3 r2 r3 r4 T hG hk3 hT
    refine ⟨fun hk => ?_, fun hk => ?_, fun hk => absurd hk hk3⟩
    · subst hk
      have ht : tOf s (r2, r3, r4, 2, k2, k3) = .inr (stA s, r2, r4) := if_pos rfl
      rw [ht] at hT
      simpa using pre_ne hT
    · subst hk
      have hk1 : k1 ≠ 2 := fun h => hG ⟨h, rfl⟩
      have ht : tOf s (r2, r3, r4, k1, 2, k3) = .inr (r2, r3, r4) := by simp [tOf, hk1]
      rw [ht] at hT
      simpa [hk1] using pre_ne hT
  obtain ⟨p1, p2, p3⟩ := prop hG12 hG3 h1
  obtain ⟨p1', p2', p3'⟩ := prop hG12' hG3' h2
  obtain ⟨er2, er3, er4, ek1, ek2, ek3, eY1, eY2, -, eY4⟩ := asm_inj he p1 p2 p3 p1' p2' p3'
  simp only at er2 er3 er4 ek1 ek2 ek3 eY1 eY2 eY4
  subst er2 er3 er4 ek1 ek2 ek3
  refine ⟨rfl, ?_⟩
  by_cases hk1 : k1 = 2
  · subst hk1
    have ht : tOf s (r2, r3, r4, 2, k2, k3) = .inr (stA s, r2, r4) := if_pos rfl
    rw [ht] at h1 h2
    have a1 := (tri_extract h1).1
    have a2 := (tri_extract h2).1
    have b1 : pre T' = pre T'' := by simpa using eY1 rfl
    have b4 : post T' = post T'' := by simpa using eY4
    rw [a1, a2, b1, b4]
  · by_cases hk2 : k2 = 2
    · subst hk2
      have ht : tOf s (r2, r3, r4, k1, 2, k3) = .inr (r2, r3, r4) := by simp [tOf, hk1]
      rw [ht] at h1 h2
      have a1 := (tri_extract h1).1
      have a2 := (tri_extract h2).1
      have b1 : pre T' = pre T'' := by simpa [hk1] using eY2 rfl
      have b4 : post T' = post T'' := by simpa [hk1] using eY4
      rw [a1, a2, b1, b4]
    · have ht : tOf s (r2, r3, r4, k1, k2, k3) = .inl r4 := by simp [tOf, hk1, hk2]
      rw [ht] at h1 h2
      have a1 := (single_extract h1).1
      have a2 := (single_extract h2).1
      have b4 : T'.reduceOption = T''.reduceOption := by simpa [hk1, hk2] using eY4
      rw [a1, a2, b4]

/-! Width one -/

theorem asm_chain0 {s : St} {r1 r2 r3 r4 : Fin 4} {k1 k2 k3 : Fin 3}
    (g1 : GapGood s k1 r1 r2 []) (g2 : GapGood s k2 r2 r3 []) (g3 : GapGood s k3 r3 r4 []) :
    (asm r1 r2 r3 r4 k1 k2 k3 [] [] [] []).IsChain (rel s) := by
  unfold asm
  have c1 := gap_chain g1
  have c2 := gap_chain g2
  have c3 := gap_chain g3
  rw [← List.cons_append] at c1 c2 c3 ⊢
  refine chain_glue c1 ?_
  rw [← List.cons_append]
  refine chain_glue c2 ?_
  rw [← List.cons_append]
  exact chain_glue c3 (by simp)

theorem decomp0 {s : St} {T : List Tok} (hT : T ∈ Config s (0 + 1)) :
    ∃ r2 r3 r4 : Fin 4, ∃ k1 k2 k3 : Fin 3,
      Valid1P s (r2, r3, r4, k1, k2, k3) ∧ T = asm (stA s) r2 r3 r4 k1 k2 k3 [] [] [] [] := by
  obtain ⟨r2, r3, r4, hnd, hF⟩ := four_c0 hT
  obtain ⟨A0, A1, A2, A3, A4, hTe, h0, h1, h2, h3, h4⟩ := split4 hF
  obtain ⟨hnd0, hcov0, hch, hhd, hlast, hcnt⟩ := hT
  have hA0 : A0 = [] := by
    rcases A0 with _ | ⟨t, A0'⟩
    · rfl
    · exfalso
      rw [hTe] at hhd
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhd
      have := h0 t List.mem_cons_self
      rw [hhd] at this
      simp [c0] at this
  subst hA0
  rw [List.nil_append] at hTe
  subst hTe
  have hl : (some (r4, 0) :: A4).getLast? = some (some (2, 0)) := by
    rw [show some (stA s, 0) :: (A1 ++ some (r2, 0) :: (A2 ++ some (r3, 0) :: (A3 ++ some (r4, 0) :: A4)))
      = (some (stA s, 0) :: A1 ++ some (r2, 0) :: A2 ++ some (r3, 0) :: A3) ++ some (r4, 0) :: A4 by
        simp, getLast?_append_cons] at hlast
    exact hlast
  have hA4 : A4 = [] := by
    rcases A4 with _ | ⟨b, A4'⟩
    · rfl
    · exfalso
      rw [List.getLast?_cons_cons] at hl
      have hmem := List.mem_of_mem_getLast? hl
      have := h4 _ hmem
      simp [c0] at this
  subst hA4
  have hr4 : r4 = 2 := by
    simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hl
    exact hl.1
  obtain ⟨cc1, rest1⟩ := chain_mid (L1 := some (stA s, 0) :: A1) (x := some (r2, 0)) hch
  obtain ⟨cc2, rest2⟩ := chain_mid (L1 := some (r2, 0) :: A2) (x := some (r3, 0)) rest1
  obtain ⟨cc3, -⟩ := chain_mid (L1 := some (r3, 0) :: A3) (x := some (r4, 0)) rest2
  obtain ⟨k1, Y1, g1, e1⟩ := gap_classify s (stA s) r2 A1 h1 cc1
  obtain ⟨k2, Y2, g2, e2⟩ := gap_classify s r2 r3 A2 h2 cc2
  obtain ⟨k3, Y3, g3, e3⟩ := gap_classify s r3 r4 A3 h3 cc3
  subst e1 e2 e3
  have hT' : asm (stA s) r2 r3 r4 k1 k2 k3 Y1 Y2 Y3 [] =
      some (stA s, 0) :: (gapT k1 Y1 ++ some (r2, 0) :: (gapT k2 Y2 ++ some (r3, 0) ::
        (gapT k3 Y3 ++ [some (r4, 0)]))) := by simp [asm]
  have hperm := asm_ro_perm (Y4 := []) g1 g2 g3
  rw [← hT'] at hcov0 hcnt
  have noG : ∀ {k : Fin 3} {r r' : Fin 4} {Y : List V}, GapGood s k r r' Y →
      (∀ v ∈ Y, lift v ∈ (asm (stA s) r2 r3 r4 k1 k2 k3 Y1 Y2 Y3 []).reduceOption) → k ≠ 2 := by
    intro k r r' Y g hY hk
    subst hk
    obtain ⟨hne, -⟩ := good_two g
    obtain ⟨y, Y', rfl⟩ := List.exists_cons_of_ne_nil hne
    have := (hcov0 (lift y)).mp (hY y List.mem_cons_self)
    simp [lift] at this
  have mem_of : ∀ v ∈ Y1 ++ Y2 ++ Y3, lift v ∈ (asm (stA s) r2 r3 r4 k1 k2 k3 Y1 Y2 Y3 []).reduceOption := by
    intro v hv
    rw [hperm.mem_iff]
    simp only [List.append_nil, List.mem_cons]
    right; right; right; right
    exact List.mem_map_of_mem hv
  have hk1 := noG g1 (fun v hv => mem_of v (by simp [hv]))
  have hk2 := noG g2 (fun v hv => mem_of v (by simp [hv]))
  have hk3 := noG g3 (fun v hv => mem_of v (by simp [hv]))
  have hY1 := good_nil g1 hk1
  have hY2 := good_nil g2 hk2
  have hY3 := good_nil g3 hk3
  subst hY1 hY2 hY3
  rw [count_none_asm] at hcnt
  exact ⟨r2, r3, r4, k1, k2, k3, ⟨hnd, gapP_of_good g1, gapP_of_good g2, gapP_of_good g3, hcnt, hk1, hk2,
    hk3, hr4⟩, hT'.symm ▸ rfl⟩

theorem base_mem {s : St} {σ : Sk} (hv : Valid1P s σ) :
    asm (stA s) σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2.1 σ.2.2.2.2.2 [] [] [] [] ∈ Config s (0 + 1) := by
  obtain ⟨r2, r3, r4, k1, k2, k3⟩ := σ
  obtain ⟨hnd, gp1, gp2, gp3, hcnt, hk1, hk2, hk3, hr4⟩ := hv
  have g1 := good_of_gapP gp1 hk1
  have g2 := good_of_gapP gp2 hk2
  have g3 := good_of_gapP gp3 hk3
  have hperm := asm_ro_perm (Y4 := []) g1 g2 g3
  refine ⟨hperm.nodup_iff.mpr (nodup_col0_lift.mpr ⟨hnd, by simp⟩), ?_, asm_chain0 g1 g2 g3, rfl, ?_,
    by rw [count_none_asm]; exact hcnt⟩
  · intro w
    rw [hperm.mem_iff]
    exact (cov_lift_iff hnd _ 0).mpr (by simp) w
  · simp only at hr4
    subst hr4
    have e : asm (stA s) r2 r3 2 k1 k2 k3 [] [] [] [] =
        (some (stA s, 0) :: gapT k1 [] ++ some (r2, 0) :: gapT k2 [] ++ some (r3, 0) :: gapT k3 []) ++
          [some (2, 0)] := by simp [asm]
    simp only
    rw [e, List.getLast?_append, List.getLast?_singleton]
    rfl

theorem card_one (s : St) : (Config s 1).Finite ∧
    ((Config s 1).ncard : ℤ) = ((Finset.univ.filter fun σ => valid1B s σ = true).card : ℤ) := by
  let Φ : {σ : Sk // valid1B s σ = true} → ↥(Config s (0 + 1)) := fun σ =>
    ⟨_, base_mem ((valid1B_iff s σ.1).mp σ.2)⟩
  have hinj : Function.Injective Φ := by
    rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩ he
    have he' := congrArg Subtype.val he
    obtain ⟨r2, r3, r4, k1, k2, k3⟩ := σ
    obtain ⟨r2', r3', r4', k1', k2', k3'⟩ := τ
    have v1 := (valid1B_iff s _).mp hσ
    have v2 := (valid1B_iff s _).mp hτ
    obtain ⟨-, -, -, -, -, a1, a2, a3, -⟩ := v1
    obtain ⟨-, -, -, -, -, b1, b2, b3, -⟩ := v2
    obtain ⟨e2, e3, e4, f1, f2, f3, -⟩ := asm_inj he' (fun h => absurd h a1) (fun h => absurd h a2)
      (fun h => absurd h a3) (fun h => absurd h b1) (fun h => absurd h b2) (fun h => absurd h b3)
    simp only at e2 e3 e4 f1 f2 f3
    subst e2 e3 e4 f1 f2 f3
    rfl
  have hsurj : Function.Surjective Φ := by
    rintro ⟨T, hT⟩
    obtain ⟨r2, r3, r4, k1, k2, k3, hv, rfl⟩ := decomp0 hT
    exact ⟨⟨(r2, r3, r4, k1, k2, k3), (valid1B_iff s _).mpr hv⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · have : Finite ↥(Config s (0 + 1)) := Finite.of_surjective Φ hsurj
    exact Set.toFinite _
  · have hc := Nat.card_eq_of_bijective Φ ⟨hinj, hsurj⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    rw [← Nat.card_coe_set_eq]
    exact_mod_cast hc.symm

/-! Counting by the column transfer -/

noncomputable def N (s : St) (w : ℕ) : ℤ := ((Config s w).ncard : ℤ)

theorem cast_sum_map (L : List Sk) (f : Sk → ℕ) :
    ((L.map f).sum : ℤ) = (L.map fun σ => (f σ : ℤ)).sum := by
  induction L with
  | nil => simp
  | cons σ L ih => simp [ih]

theorem card_step {s : St} {m : ℕ} (hm : 1 ≤ m) (hfin : ∀ t : St, (Config t m).Finite) :
    (Config s (m + 1)).Finite ∧ N s (m + 1) = ((table s).map fun σ => N (tOf s σ) m).sum := by
  classical
  have hval : ∀ σ : {σ : Sk // σ ∈ (table s).toFinset}, ValidP s σ.1 := fun σ =>
    (validB_iff s σ.1).mp (table_sound s σ.1 (List.mem_toFinset.mp σ.2))
  let Φ : (Σ σ : {σ : Sk // σ ∈ (table s).toFinset}, ↥(Config (tOf s σ.1) m)) → ↥(Config s (m + 1)) :=
    fun x => ⟨ins s x.1.1 x.2.1, backward hm (hval x.1) x.2.2⟩
  have hinj : Function.Injective Φ := by
    rintro ⟨⟨σ, hσ⟩, ⟨T', hT'⟩⟩ ⟨⟨τ, hτ⟩, ⟨T'', hT''⟩⟩ he
    have he' : ins s σ T' = ins s τ T'' := congrArg Subtype.val he
    obtain ⟨rfl, rfl⟩ := ins_inj (hval ⟨σ, hσ⟩) (hval ⟨τ, hτ⟩) hT' hT'' he'
    rfl
  have hsurj : Function.Surjective Φ := by
    rintro ⟨T, hT⟩
    obtain ⟨σ, hv, T', hT', he⟩ := forward hm hT
    have hσ : σ ∈ (table s).toFinset :=
      List.mem_toFinset.mpr (table_complete s σ ((validB_iff s σ).mpr hv))
    exact ⟨⟨⟨σ, hσ⟩, ⟨T', hT'⟩⟩, Subtype.ext he⟩
  haveI : ∀ σ : {σ : Sk // σ ∈ (table s).toFinset}, Finite ↥(Config (tOf s σ.1) m) :=
    fun σ => (hfin _).to_subtype
  refine ⟨?_, ?_⟩
  · have : Finite ↥(Config s (m + 1)) := Finite.of_surjective Φ hsurj
    exact Set.toFinite _
  · have hc := Nat.card_eq_of_bijective Φ ⟨hinj, hsurj⟩
    rw [Nat.card_sigma] at hc
    simp only [Nat.card_coe_set_eq] at hc
    unfold N
    rw [← hc]
    rw [Finset.sum_coe_sort (table s).toFinset (fun σ => (Config (tOf s σ) m).ncard)]
    rw [List.sum_toFinset _ (table_nodup s), cast_sum_map]

theorem fin_all : ∀ w : ℕ, 1 ≤ w → ∀ s : St, (Config s w).Finite := by
  intro w hw
  induction w with
  | zero => omega
  | succ w ih =>
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · exact fun s => (card_one s).1
    · exact fun s => (card_step hpos (ih hpos)).1

theorem N_step {w : ℕ} (hw : 1 ≤ w) (s : St) :
    N s (w + 1) = ((table s).map fun σ => N (tOf s σ) w).sum :=
  (card_step hw (fin_all w hw)).2

theorem N_one (s : St) : N s 1 = V1.getD (idx s) 0 := by
  unfold N
  rw [(card_one s).2, base_count]

theorem N_vals (s : St) : N s 1 = V1.getD (idx s) 0 ∧ N s 3 = V3.getD (idx s) 0 ∧
    N s 5 = V5.getD (idx s) 0 ∧ N s 7 = V7.getD (idx s) 0 ∧ N s 9 = V9.getD (idx s) 0 ∧
    N s 2 = V2.getD (idx s) 0 ∧ N s 4 = V4.getD (idx s) 0 ∧ N s 6 = V6.getD (idx s) 0 ∧
    N s 8 = V8.getD (idx s) 0 := by
  have h1 : ∀ s, N s 1 = V1.getD (idx s) 0 := N_one
  have h2 : ∀ s, N s 2 = V2.getD (idx s) 0 := fun s => by
    rw [N_step (by norm_num), (steps s).1]
    simp only [h1]
  have h3 : ∀ s, N s 3 = V3.getD (idx s) 0 := fun s => by
    rw [N_step (by norm_num), (steps s).2.1]
    simp only [h2]
  have h4 : ∀ s, N s 4 = V4.getD (idx s) 0 := fun s => by
    rw [N_step (by norm_num), (steps s).2.2.1]
    simp only [h3]
  have h5 : ∀ s, N s 5 = V5.getD (idx s) 0 := fun s => by
    rw [N_step (by norm_num), (steps s).2.2.2.1]
    simp only [h4]
  have h6 : ∀ s, N s 6 = V6.getD (idx s) 0 := fun s => by
    rw [N_step (by norm_num), (steps s).2.2.2.2.1]
    simp only [h5]
  have h7 : ∀ s, N s 7 = V7.getD (idx s) 0 := fun s => by
    rw [N_step (by norm_num), (steps s).2.2.2.2.2.1]
    simp only [h6]
  have h8 : ∀ s, N s 8 = V8.getD (idx s) 0 := fun s => by
    rw [N_step (by norm_num), (steps s).2.2.2.2.2.2.1]
    simp only [h7]
  have h9 : ∀ s, N s 9 = V9.getD (idx s) 0 := fun s => by
    rw [N_step (by norm_num), (steps s).2.2.2.2.2.2.2]
    simp only [h8]
  exact ⟨h1 s, h3 s, h5 s, h7 s, h9 s, h2 s, h4 s, h6 s, h8 s⟩

theorem sum_comb (L : List Sk) (f9 f7 f5 f3 f1 : Sk → ℤ) :
    (L.map f9).sum - 21 * (L.map f7).sum + 26 * (L.map f5).sum - 44 * (L.map f3).sum +
      8 * (L.map f1).sum =
    (L.map fun σ => f9 σ - 21 * f7 σ + 26 * f5 σ - 44 * f3 σ + 8 * f1 σ).sum := by
  induction L with
  | nil => simp
  | cons σ L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    ring

theorem lin (k : ℕ) : ∀ s : St, N s (9 + k) - 21 * N s (7 + k) + 26 * N s (5 + k) -
    44 * N s (3 + k) + 8 * N s (1 + k) = 0 := by
  induction k with
  | zero =>
    intro s
    obtain ⟨h1, h3, h5, h7, h9, -⟩ := N_vals s
    simp only [Nat.add_zero, h1, h3, h5, h7, h9]
    exact ident s
  | succ k ih =>
    intro s
    rw [show 9 + (k + 1) = (9 + k) + 1 by ring, show 7 + (k + 1) = (7 + k) + 1 by ring,
      show 5 + (k + 1) = (5 + k) + 1 by ring, show 3 + (k + 1) = (3 + k) + 1 by ring,
      show 1 + (k + 1) = (1 + k) + 1 by ring]
    rw [N_step (by omega), N_step (by omega), N_step (by omega), N_step (by omega), N_step (by omega),
      sum_comb]
    simp [ih]

/-! From the lists of the statement to the strip of width 2n + 2 -/

def emb {n : ℕ} (v : OMA.S_oeis_a390791.Vertex n) : V := (v.1, v.2.val)

theorem emb_injective (n : ℕ) : Function.Injective (@emb n) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [emb, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1
  rw [Fin.ext h2]

theorem adj_emb {n : ℕ} (u v : OMA.S_oeis_a390791.Vertex n) :
    adjN (emb u) (emb v) ↔ OMA.S_oeis_a390791.adjacent u v := by
  simp only [adjN, OMA.S_oeis_a390791.adjacent, emb, cadj, Fin.ext_iff]

theorem ro_map_emb {n : ℕ} (p : List (OMA.S_oeis_a390791.Vertex n)) :
    (p.map (fun v => some (emb v))).reduceOption = p.map emb := by
  have e : p.map (fun v => some (emb v)) = (p.map emb).map some := by rw [List.map_map]; rfl
  rw [e, ro_map_some]

theorem transport (n : ℕ) : (OMA.S_oeis_a390791.a n : ℤ) = N (.inl 0) (2 * n + 2) := by
  unfold N OMA.S_oeis_a390791.a
  congr 1
  apply Set.ncard_congr (fun p _ => p.map (fun v => some (emb v)))
  · rintro p ⟨hnd, hall, hch, hhd, hl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ro_map_emb]
      exact (List.nodup_map_iff (emb_injective n)).mpr hnd
    · intro w
      rw [ro_map_emb]
      constructor
      · intro hw
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp hw
        exact v.2.isLt
      · intro hw
        exact List.mem_map.mpr ⟨(w.1, ⟨w.2, hw⟩), hall _, rfl⟩
    · rw [List.isChain_map]
      exact hch.imp (fun u v h => (adj_emb u v).mpr h)
    · rw [List.head?_map, hhd]
      rfl
    · rw [List.getLast?_map, hl]
      simp only [Option.map_some, emb, Fin.val_last, Option.some.injEq]
      congr 2
    · show List.count none _ = 0
      rw [List.count_eq_zero]
      simp
  · intro p q _ _ h
    exact (List.map_injective_iff.mpr (fun a b hab => emb_injective n (Option.some.inj hab))) h
  · intro T hT
    obtain ⟨he, hnd, hcov, -, hch, hhd, hl⟩ := single_extract hT
    have hlt : ∀ w ∈ T.reduceOption, w.2 < 2 * n + 2 := fun w hw => (hcov w).mp hw
    let p : List (OMA.S_oeis_a390791.Vertex n) := T.reduceOption.pmap (fun w h => (w.1, ⟨w.2, h⟩)) hlt
    have hp : p.map emb = T.reduceOption := by
      simp only [p, List.map_pmap, emb]
      rw [List.pmap_eq_map]
      simp
    have hp' : p.map (fun v => some (emb v)) = T := by
      have e : p.map (fun v => some (emb v)) = (p.map emb).map some := by rw [List.map_map]; rfl
      rw [e, hp, ← he]
    refine ⟨p, ⟨?_, ?_, ?_, ?_, ?_⟩, hp'⟩
    · exact List.Nodup.of_map emb (hp ▸ hnd)
    · intro v
      have hv : emb v ∈ T.reduceOption := (hcov _).mpr v.2.isLt
      rw [← hp] at hv
      obtain ⟨u, hu, hue⟩ := List.mem_map.mp hv
      rw [emb_injective n hue] at hu
      exact hu
    · have hc : (p.map emb).IsChain adjN := by rw [hp]; exact hch
      rw [List.isChain_map] at hc
      exact hc.imp (fun u v h => (adj_emb u v).mp h)
    · have : (p.map emb).head? = some (0, 0) := by rw [hp]; simpa [stA] using hhd
      rw [List.head?_map] at this
      cases h' : p.head? with
      | none => rw [h'] at this; simp at this
      | some v =>
        rw [h'] at this
        simp only [Option.map_some, Option.some.injEq] at this
        congr 1
        exact emb_injective n (by rw [this]; rfl)
    · have : (p.map emb).getLast? = some (2, 2 * n + 1) := by
        rw [hp, hl]
        congr 2
      rw [List.getLast?_map] at this
      cases h' : p.getLast? with
      | none => rw [h'] at this; simp at this
      | some v =>
        rw [h'] at this
        simp only [Option.map_some, Option.some.injEq] at this
        congr 1
        exact emb_injective n (by rw [this]; simp [emb])

theorem final_claim :
    OMA.S_oeis_a390791.a 0 = 6 ∧ OMA.S_oeis_a390791.a 1 = 100 ∧ OMA.S_oeis_a390791.a 2 = 1940 ∧
    OMA.S_oeis_a390791.a 3 = 38404 ∧
    ∀ n : ℕ, (OMA.S_oeis_a390791.a (n + 4) : ℤ) =
      21 * (OMA.S_oeis_a390791.a (n + 3) : ℤ) - 26 * (OMA.S_oeis_a390791.a (n + 2) : ℤ) +
        44 * (OMA.S_oeis_a390791.a (n + 1) : ℤ) - 8 * (OMA.S_oeis_a390791.a n : ℤ) := by
  obtain ⟨-, -, -, -, -, h2, h4, h6, h8⟩ := N_vals (.inl 0)
  obtain ⟨i2, i4, i6, i8⟩ := initial
  have t0 := transport 0
  have t1 := transport 1
  have t2 := transport 2
  have t3 := transport 3
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one] at t0 t1 t2 t3
  norm_num at t0 t1 t2 t3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : (OMA.S_oeis_a390791.a 0 : ℤ) = 6 := by rw [t0, h2]; exact i2
    exact_mod_cast this
  · have : (OMA.S_oeis_a390791.a 1 : ℤ) = 100 := by rw [t1, h4]; exact i4
    exact_mod_cast this
  · have : (OMA.S_oeis_a390791.a 2 : ℤ) = 1940 := by rw [t2, h6]; exact i6
    exact_mod_cast this
  · have : (OMA.S_oeis_a390791.a 3 : ℤ) = 38404 := by rw [t3, h8]; exact i8
    exact_mod_cast this
  · intro n
    have hl := lin (2 * n + 1) (.inl 0)
    rw [transport, transport, transport, transport, transport]
    rw [show 2 * (n + 4) + 2 = 9 + (2 * n + 1) by ring, show 2 * (n + 3) + 2 = 7 + (2 * n + 1) by ring,
      show 2 * (n + 2) + 2 = 5 + (2 * n + 1) by ring, show 2 * (n + 1) + 2 = 3 + (2 * n + 1) by ring,
      show 2 * n + 2 = 1 + (2 * n + 1) by ring]
    linarith

end A390791Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a390791.main := by
  exact A390791Proof.final_claim
