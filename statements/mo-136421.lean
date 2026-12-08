import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Infix
import Mathlib.Order.Bounds.Basic

/-!
# Maximum subrectangle of a diagonally weighted permutation matrix

Source: https://mathoverflow.net/questions/136421 (Predrag Punosevac).
The points are the entries of D P, in column order. Their distinct row
coordinates form a permutation. Choosing a row interval masks the weights
outside it by zero. A column interval is any contiguous slice of that list.
This gives the exact rectangle sum, with the empty slice permitted. For
order at least two, an off-permutation zero cell realizes the empty score
by a nonempty rectangle; order one with a required nonempty rectangle has
the single entry as its answer.

The endpoint search bisects two ranges simultaneously, replacing fixed
column runs by constant-size maximum-subarray summaries. The recurrence
counts linear work per unit of endpoint range in the compressed search.
For the published quadratic-time result see Barbay, Chan, Navarro and
Pérez-Lantero, Maximum-weight planar boxes in O(n²) time (and better).
-/

namespace OMA.S_mo_136421

structure Score where
  total : ℝ
  pref : ℝ
  suff : ℝ
  best : ℝ

def zero : Score := ⟨0, 0, 0, 0⟩
noncomputable def single (v : ℝ) : Score :=
  ⟨v, max 0 v, max 0 v, max 0 v⟩
noncomputable def join (s t : Score) : Score :=
  ⟨s.total + t.total, max s.pref (s.total + t.pref),
   max t.suff (s.suff + t.total), max (max s.best t.best) (s.suff + t.pref)⟩

abbrev Point := ℕ × ℝ
abbrev Token := Sum Score Point

def enabled (a b r : ℕ) : Prop := a ≤ r ∧ r ≤ b
instance (a b r : ℕ) : Decidable (enabled a b r) := by unfold enabled; infer_instance
noncomputable def weight (a b : ℕ) (p : Point) : ℝ :=
  if enabled a b p.1 then p.2 else 0

/-- Merge adjacent fixed words; conditional points remain in column order. -/
noncomputable def push (s : Score) : List Token → List Token
  | .inl t :: rest => .inl (join s t) :: rest
  | rest => .inl s :: rest

/-- Classify a point at the extremes of both inclusive endpoint ranges. -/
noncomputable def compress (a b h : ℕ) : List Token → List Token
  | [] => []
  | .inl s :: rest => push s (compress a b h rest)
  | .inr p :: rest =>
      let tail := compress a b h rest
      if a + h - 1 ≤ p.1 ∧ p.1 ≤ b then push (single p.2) tail
      else if p.1 < a ∨ b + h - 1 < p.1 then push (single 0) tail
      else .inr p :: tail

noncomputable def evaluate (a b : ℕ) : List Token → Score
  | [] => zero
  | .inl s :: rest => join s (evaluate a b rest)
  | .inr p :: rest => join (single (weight a b p)) (evaluate a b rest)

/-- Rows run through [a,a+2^k) and [b,b+2^k) for the two endpoints. -/
noncomputable def solve : ℕ → ℕ → ℕ → List Token → ℝ
  | 0, a, b, ts => (evaluate a b ts).best
  | k + 1, a, b, ts =>
      let h := 2 ^ k
      let sub (u v : ℕ) := solve k u v (compress u v h ts)
      max (max (sub a b) (sub (a+h) b)) (max (sub a (b+h)) (sub (a+h) (b+h)))

/-- Total units of normalized-node work, with one unit per unit of endpoint
range and four half-size descendants. -/
def work : ℕ → ℕ
  | 0 => 1
  | k + 1 => 4 * work k + 2 ^ (k + 1)

/-- The rows which are still conditional, in their original column order. -/
def rows : List Token → List ℕ
  | [] => []
  | .inl _ :: rest => rows rest
  | .inr p :: rest => p.1 :: rows rest

/-- Scalar-work units for the actual recursion: one scan and its constant
overhead per child; a single scan and overhead at a leaf. A token, a join,
a classification and a running maximum use boundedly many scalar operations. -/
noncomputable def visits : ℕ → ℕ → ℕ → List Token → ℕ
  | 0, _, _, ts => ts.length + 1
  | k + 1, a, b, ts =>
      let h := 2 ^ k
      let sub (u v : ℕ) := visits k u v (compress u v h ts)
      4*(ts.length+1) + sub a b + sub (a+h) b + sub a (b+h) + sub (a+h) (b+h)

/-- Every contiguous interval of the masked column list is one candidate. -/
def values (k : ℕ) (ps : List Point) : Set ℝ :=
  {v | ∃ a < 2^k, ∃ b < 2^k, ∃ s : List ℝ,
    s <:+: ps.map (weight a b) ∧ s.sum = v}

/-- Exactness for every input in column order (including permutation support);
and the dyadic quadratic work bound. -/
theorem main :
    (∀ k (ps : List Point), IsGreatest (values k ps)
      (solve k 0 0 (ps.map Sum.inr))) ∧
    (∀ k (ps : List Point), ps.length ≤ 2^k → (ps.map Prod.fst).Nodup →
      visits k 0 0 (ps.map Sum.inr) ≤ 24 * work k) ∧
    (∀ k : ℕ, work k = 2 * (2^k)^2 - 2^k) := by
  sorry

end OMA.S_mo_136421
