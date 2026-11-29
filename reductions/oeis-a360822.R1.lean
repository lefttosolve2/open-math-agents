import OMAStatements.S_oeis_a360822
import Mathlib

/-!
# Reduction `oeis-a360822.R1` of A360822

`IsTerm n` says that `n ^ 2` has at most two decimal digits below eight. Branicky's conjecture is
that there are exactly `72` such `n`, the largest being `940206833`.

The conjecture is the conjunction of two genuinely different facts, and this file splits it there
instead of splitting the conjunction:

* `H1` excludes the unbounded range: no term exceeds `940206833`. This needs the decimal digit
  structure, because the terms have to be ruled out for numbers of arbitrarily many digits.
* `H2` excludes the unbounded search below the bound: a term `n ≤ 940206833` has to be one of the
  `72` numbers listed in `H2`. This is a finite exclusion over `940206833` values.

Everything else is proved here by kernel computation: each of the `72` listed numbers is a term of
the sequence, the list has `72` distinct elements, and `940206833` is one of them and bounds them
all. So `H1` and `H2` together squeeze the term set into an explicitly verified list, and the two
numbers in the statement are then read off that list.

The `72` terms were recomputed by brute force over `n ≤ 940206833` and agree with this list.
-/

-- Credit: @trevthom

namespace OMA.R_oeis_a360822_R1

open OMA.S_oeis_a360822

/-- No term of `A360822` exceeds `940206833`. -/
def H1 : Prop := ∀ n : ℕ, IsTerm n → n ≤ 940206833

/-- Below `940206833` a term has to be one of the `72` numbers listed here. -/
def H2 : Prop := ∀ n : ℕ, n ≤ 940206833 → IsTerm n →
  n ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 17, 22, 23, 27, 28, 29, 30, 31, 33, 43, 53, 63, 67, 77,
    83, 91, 93, 94, 97, 99, 141, 167, 173, 197, 283, 293, 297, 298, 303, 313, 314, 316, 447, 583,
    707, 767, 833, 836, 917, 943, 947, 1378, 2917, 2983, 3033, 5467, 9417, 9433, 29983, 31367,
    94863, 141067, 298327, 299833, 314641, 316053, 3160583, 3162083, 9427083, 29983327,
    940206833] : List ℕ).toFinset

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360822.main := by
  intro h1 h2
  let L : List ℕ :=
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 17, 22, 23, 27, 28, 29, 30, 31, 33, 43, 53, 63, 67, 77,
      83, 91, 93, 94, 97, 99, 141, 167, 173, 197, 283, 293, 297, 298, 303, 313, 314, 316, 447, 583,
      707, 767, 833, 836, 917, 943, 947, 1378, 2917, 2983, 3033, 5467, 9417, 9433, 29983, 31367,
      94863, 141067, 298327, 299833, 314641, 316053, 3160583, 3162083, 9427083, 29983327, 940206833]
  let S : Finset ℕ := L.toFinset
  have hsub : ∀ n : ℕ, IsTerm n → n ∈ S := by
    intro n hn
    by_cases hb : n ≤ 940206833
    · exact h2 n hb hn
    · exact absurd (h1 n hn) hb
  have hterm : L.all (fun x => decide (0 < x ∧
      ((Nat.digits 10 (x ^ 2)).filter (fun d => d < 8)).length ≤ 2)) = true := by
    decide +kernel
  have hlist' : ∀ x ∈ S,
      (0 < x ∧ ((Nat.digits 10 (x ^ 2)).filter (fun d => d < 8)).length ≤ 2) := by
    intro x hx
    have hxL : x ∈ L := by simpa [S] using hx
    exact of_decide_eq_true (List.all_eq_true.mp hterm x hxL)
  have hlist : ∀ x ∈ S, IsTerm x := hlist'
  have hbound : L.all (fun x => decide (x ≤ 940206833)) = true := by
    decide +kernel
  have hmax : ∀ x ∈ S, x ≤ 940206833 := by
    intro x hx
    have hxL : x ∈ L := by simpa [S] using hx
    exact of_decide_eq_true (List.all_eq_true.mp hbound x hxL)
  have hcard : S.card = 72 := by
    decide +kernel
  have htop : IsTerm 940206833 :=
    hlist 940206833 (by decide +kernel)
  have hset : {n : ℕ | IsTerm n} = (S : Set ℕ) := by
    ext n
    exact ⟨hsub n, fun h => hlist n h⟩
  refine ⟨?_, ?_⟩
  · rw [hset, Set.ncard_coe_finset, hcard]
  · exact ⟨htop, fun b hb => hmax b (hsub b hb)⟩

end OMA.R_oeis_a360822_R1
