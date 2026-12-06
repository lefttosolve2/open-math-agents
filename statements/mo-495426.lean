import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# How many independent distances does a planar point set have?

Source: https://mathoverflow.net/questions/495426 (Manfred Weis)
Credit: @QYshen-0521
Jack Edward Tisdell suggested trilateration and explained the reflection
obstruction in the source comments. These are standard techniques.

The author specifies global rigidity in the comments. We consider pair
choices made for n labelled distinct points, with no restriction on their
placement. Squared distances are coordinates. Squaring is a homeomorphism
on the positive lengths. We call the coordinates independent if they can
be freely varied in an open set of assignments. A fixed choice of pairs
determines the configuration globally if matching lengths force every
distance to match, for all distinct placements. This is congruence of
labelled finite Euclidean configurations. The quantifier includes placements
with collinear triples.

The theorem uses a uniform requirement on fixed pairs. It does not address
the minimum for generic placements or the optimal adaptive query count.

The independent count 2n − 3 uses truncated subtraction, so it is zero
for n = 0, 1. For n ≥ 2 the fan of two anchors attains the count. It
allows reconstruction up to one height sign per remaining point. The
fan is globally determining for n = 2, 3. For n ≥ 4 no freely assignable
set is uniformly globally determining. Every unordered pair is necessary.

The final clause treats choices based on earlier measurements. For n ≥ 3
one can select a third anchor from the fan data alone. Reading its distances
to the remaining n − 3 points suffices for global reconstruction. Its
distances to the two initial anchors are already in the fan.
-/

namespace OMA.S_mo_495426

abbrev Pt := ℝ × ℝ

def dsq (p q : Pt) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

def lengths {n} {α : Type} (e : α → Fin n × Fin n) (p : Fin n → Pt) : α → ℝ :=
  fun i => dsq (p (e i).1) (p (e i).2)

def Free {n} {α : Type} (e : α → Fin n × Fin n) : Prop :=
  (interior {d | ∃ p, Function.Injective p ∧ lengths e p = d}).Nonempty

def Determines {n} {α : Type} (e : α → Fin n × Fin n) : Prop :=
  ∀ p q, Function.Injective p → Function.Injective q → lengths e p = lengths e q →
    ∀ i j, dsq (p i) (p j) = dsq (q i) (q j)

def Covers {n} {α : Type} (e : α → Fin n × Fin n) : Prop :=
  ∀ i j, i ≠ j → ∃ k, e k = (i, j) ∨ e k = (j, i)

def fan (r : ℕ) : Option (Bool × Fin r) → Fin (r + 2) × Fin (r + 2)
  | none => (0, 1)
  | some (b, i) => (if b then 1 else 0, i.succ.succ)

/-- Reconstruct modulo translation and rotation. Each remaining height
has two possible signs. -/
noncomputable def rebuild {r} (d : Option (Bool × Fin r) → ℝ) (s : Fin r → Bool) :
    Fin (r + 2) → Pt :=
  let c := Real.sqrt (d none)
  Fin.cons (0, 0) (Fin.cons (c, 0) (fun i =>
    let u := d (some (false, i))
    let x := (d none + u - d (some (true, i))) / (2 * c)
    let y := Real.sqrt (u - x ^ 2)
    (x, if s i then y else -y)))

theorem main :
    (∀ n (α : Type) [Fintype α] (e : α → Fin n × Fin n),
      (Free e → Fintype.card α ≤ 2 * n - 3) ∧
      (Determines e ↔ Covers e) ∧
      (Determines e → n.choose 2 ≤ Fintype.card α) ∧
      (4 ≤ n → ¬ (Free e ∧ Determines e))) ∧
    (∀ r, Free (fan r) ∧ Fintype.card (Option (Bool × Fin r)) = 2 * (r + 2) - 3) ∧
    (Determines (fan 0) ∧ Determines (fan 1)) ∧
    (∀ r (p : Fin (r + 2) → Pt), Function.Injective p → ∃ s : Fin r → Bool,
      ∀ i j, dsq (p i) (p j) = dsq (rebuild (lengths (fan r) p) s i)
        (rebuild (lengths (fan r) p) s j)) ∧
    (∀ (r : ℕ), 0 < r → ∀ d : Option (Bool × Fin r) → ℝ,
      ∃ k : Fin r, ∀ p q : Fin (r + 2) → Pt, Function.Injective p → Function.Injective q →
        lengths (fan r) p = d → lengths (fan r) q = d →
        (∀ i, dsq (p k.succ.succ) (p i) = dsq (q k.succ.succ) (q i)) →
        ∀ i j, dsq (p i) (p j) = dsq (q i) (q j)) := by
  sorry

end OMA.S_mo_495426
