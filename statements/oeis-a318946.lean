import Mathlib

/-!
# A318946: Column 1 of triangle A318945 (valleys of altitude 1 in non-decreasing Dyck paths)

Source: https://oeis.org/A318946 (OEIS Foundation, CC BY-SA 4.0) and https://oeis.org/A318945.
Credit: @VestigeClub

Entry A318946 (offset 0): Column 1 of triangle A318945.
Data: 0, 0, 0, 1, 5, 19, 64, 201, 603, 1752, 4973, 13871, ...

Entry A318945 (N. J. A. Sloane, from Czabarka, Flórez, Junes, and Ramírez, "Enumerations of
peaks and valleys on non-decreasing Dyck paths", Discrete Mathematics 341(10), 2018, 2789-2807)
gives the triangle T(n, k) (n >= 2, 0 <= k <= n - 2) counting the total number of valleys of
altitude k across all non-decreasing Dyck paths of semilength n (rows begin: 1; 4, 1; 13, 5, 1;
39, 19, 6, 1; 112, 64, 26, 7, 1; 313, 201, 97, 34, 8, 1; ...). Column 1 (k = 1) padded with
zeros for n < 3 is A318946: 0, 0, 0, 1, 5, 19, 64, 201, ...

Conjectures from Colin Barker (Oct 28 2018):
  G.f.: x^3 * (1 - x)^2 / ((1 - 2*x)^2 * (1 - 3*x + x^2)).
  a(n) = 7*a(n-1) - 17*a(n-2) + 16*a(n-3) - 4*a(n-4) for n > 5.

Formalization notes:
* A path of semilength `n` is represented as `p : Fin (2 * n) → Bool`, where `true` denotes an
  up-step U = (1, 1) and `false` denotes a down-step D = (1, -1).
* `height n p i` is the altitude after the first `i` steps.
* `isDyck n p` requires `0 ≤ height n p i` for all `i ≤ 2 * n` and `height n p (2 * n) = 0`.
* `isValley n p i` holds when `0 < i.val`, step `i - 1` is D (`false`), and step `i` is U (`true`);
  the altitude of that valley is `height n p i.val`.
* `isNonDecreasingDyck n p` requires `isDyck n p` and that valley altitudes are non-decreasing
  from left to right.
* `T n k` is the sum over all non-decreasing Dyck paths of semilength `n` of the number of
  valleys of altitude `k`, and `a n = T n 1`.
* `main` states both parts of Colin Barker's conjecture: the generating function identity in
  `PowerSeries ℤ` (with the invertible denominator `(1 - 2*X)^2 * (1 - 3*X + X^2)` cleared) and
  the fourth-order linear recurrence for `n > 5`.
-/

namespace OMA.S_oeis_a318946

/-- Altitude of a path `p : Fin (2 * n) → Bool` (`true` = U, `false` = D) after `i` steps. -/
def height (n : ℕ) (p : Fin (2 * n) → Bool) (i : ℕ) : ℤ :=
  ∑ j : Fin (2 * n), if j.val < i then (if p j then (1 : ℤ) else -1) else 0

/-- `p` is a Dyck path of semilength `n`: stays at height ≥ 0 and ends at height 0. -/
def isDyck (n : ℕ) (p : Fin (2 * n) → Bool) : Prop :=
  (∀ i : ℕ, i ≤ 2 * n → 0 ≤ height n p i) ∧ height n p (2 * n) = 0

/-- Position `i` (between step `i - 1` and step `i`) is a valley `DU`. -/
def isValley (n : ℕ) (p : Fin (2 * n) → Bool) (i : Fin (2 * n)) : Prop :=
  ∃ h : 0 < i.val, p ⟨i.val - 1, by omega⟩ = false ∧ p i = true

/-- A Dyck path is non-decreasing if the altitudes of its valleys are non-decreasing left to right. -/
def isNonDecreasingDyck (n : ℕ) (p : Fin (2 * n) → Bool) : Prop :=
  isDyck n p ∧
    ∀ i j : Fin (2 * n), isValley n p i → isValley n p j → i ≤ j →
      height n p i.val ≤ height n p j.val

instance (n : ℕ) (p : Fin (2 * n) → Bool) : Decidable (isDyck n p) := by
  unfold isDyck
  exact decidable_of_iff
    ((∀ i : Fin (2 * n + 1), 0 ≤ height n p i.val) ∧ height n p (2 * n) = 0)
    ⟨fun ⟨h1, h2⟩ => ⟨fun i hi => h1 ⟨i, Nat.lt_succ_of_le hi⟩, h2⟩,
     fun ⟨h1, h2⟩ => ⟨fun i => h1 i.val (Nat.le_of_lt_succ i.isLt), h2⟩⟩

instance (n : ℕ) (p : Fin (2 * n) → Bool) (i : Fin (2 * n)) : Decidable (isValley n p i) := by
  unfold isValley
  by_cases h : 0 < i.val
  · exact decidable_of_iff (p ⟨i.val - 1, by omega⟩ = false ∧ p i = true)
      ⟨fun hp => ⟨h, hp⟩, fun ⟨_, hp⟩ => hp⟩
  · exact isFalse fun ⟨h', _⟩ => h h'

instance (n : ℕ) (p : Fin (2 * n) → Bool) : Decidable (isNonDecreasingDyck n p) := by
  unfold isNonDecreasingDyck
  infer_instance

/-- Number of valleys of altitude `k` in path `p`. -/
def valleysAtAlt (n k : ℕ) (p : Fin (2 * n) → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin (2 * n) => isValley n p i ∧ height n p i.val = (k : ℤ))).card

/-- Triangle A318945: total number of valleys of altitude `k` across all non-decreasing Dyck
paths of semilength `n`. -/
def T (n k : ℕ) : ℕ :=
  ∑ p ∈ Finset.univ.filter (isNonDecreasingDyck n), valleysAtAlt n k p

/-- A318946: Column 1 (`k = 1`) of triangle A318945. -/
def a (n : ℕ) : ℕ := T n 1

/-- Conjectures of Colin Barker (Oct 28 2018) for A318946: generating function and recurrence. -/
theorem main :
    (1 - 2 * PowerSeries.X) ^ 2 * (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n => (a n : ℤ)) =
      PowerSeries.X ^ 3 * (1 - PowerSeries.X) ^ 2 ∧
    ∀ n : ℕ, 5 < n →
      (a n : ℤ) = 7 * a (n - 1) - 17 * a (n - 2) + 16 * a (n - 3) - 4 * a (n - 4) := by
  sorry

end OMA.S_oeis_a318946
