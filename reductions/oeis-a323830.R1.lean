import OMAStatements.S_oeis_a323830

/-!
# Reduction of A323830: finite starting values, then cycles and boundedness

The target says that from every `n` some iterate of `dad` is `0`, `1` or `5`.
This file proves that claim for every `n ≤ 1000` by an explicit computation
(a table of witness times), and derives the general claim from two residual
statements about `dad`:

* `H1`: every periodic orbit of `dad` visits a value `≤ 1000`;
* `H2`: every orbit of `dad` is bounded.

Given `H2`, an orbit eventually repeats (finitely many values below its
bound), so `H1` puts some point of the orbit at `≤ 1000`; the computed
base case then finishes. The finite part is proved here by `decide +kernel`,
so only the two uniform statements remain.

Source: https://oeis.org/A323830 and https://oeis.org/A323832.
-/

namespace OMA.R_oeis_a323830_R1
open OMA.S_oeis_a323830

/-- Every periodic `dad`-orbit reaches a value at most 1000. -/
def H1 : Prop :=
  ∀ n r : ℕ, 0 < r → (dad^[r]) n = n → ∃ i : ℕ, (dad^[i]) n ≤ 1000

/-- Every `dad`-orbit is bounded. -/
def H2 : Prop :=
  ∀ n : ℕ, ∃ B : ℕ, ∀ i : ℕ, (dad^[i]) n ≤ B

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- The table of witness times: for each `n ≤ 1000`, that many `dad`-steps
land on `0`, `1` or `5`. -/
theorem base (n : ℕ) (hn : n ≤ 1000) :
    ∃ k : ℕ, (dad^[k]) n = 0 ∨ (dad^[k]) n = 1 ∨ (dad^[k]) n = 5 := by
  let times : List ℕ := [0, 0, 19, 12, 18, 0, 11, 23, 17, 4, 19, 1, 10, 29, 22, 32, 16, 5, 3, 47, 18, 15, 1, 20, 9, 2, 28, 26, 21, 13, 31, 24, 15, 1, 4, 23, 2, 18, 46, 21, 17, 51, 14, 15, 1, 24, 19, 2, 8, 10, 1, 33, 27, 24, 25, 1, 20, 19, 12, 18, 30, 1, 23, 7, 14, 29, 5, 20, 3, 22, 22, 6, 1, 7, 17, 14, 45, 12, 20, 39, 16, 28, 50, 1, 13, 7, 14, 9, 10, 14, 23, 32, 18, 26, 1, 47, 7, 14, 9, 6, 20, 43, 32, 38, 26, 35, 23, 71, 24, 9, 1, 1, 19, 12, 18, 40, 45, 23, 7, 58, 29, 6, 20, 29, 22, 2, 6, 41, 13, 17, 28, 25, 4, 20, 19, 46, 2, 36, 21, 13, 21, 24, 5, 3, 20, 33, 6, 2, 16, 21, 13, 7, 44, 25, 11, 24, 19, 22, 38, 6, 15, 13, 27, 28, 49, 1, 20, 19, 12, 18, 6, 15, 13, 7, 8, 25, 9, 30, 13, 42, 22, 6, 31, 13, 17, 38, 25, 4, 50, 63, 46, 28, 6, 21, 13, 41, 8, 25, 5, 40, 19, 36, 42, 6, 31, 53, 37, 14, 25, 4, 34, 19, 22, 48, 70, 35, 23, 27, 8, 25, 1, 20, 1, 12, 18, 6, 55, 23, 37, 8, 39, 11, 44, 19, 22, 22, 6, 31, 57, 21, 28, 15, 5, 50, 19, 12, 28, 6, 21, 13, 1, 24, 5, 17, 40, 53, 12, 18, 16, 55, 27, 1, 24, 25, 3, 44, 29, 12, 18, 26, 45, 23, 1, 24, 35, 1, 20, 19, 12, 18, 20, 11, 23, 1, 4, 19, 2, 10, 29, 22, 32, 16, 5, 3, 1, 18, 15, 2, 20, 9, 12, 28, 6, 11, 43, 21, 24, 5, 10, 14, 23, 12, 18, 16, 21, 27, 37, 48, 5, 3, 14, 59, 12, 28, 26, 31, 27, 17, 48, 25, 1, 20, 19, 1, 18, 40, 31, 33, 21, 34, 5, 29, 14, 29, 12, 22, 6, 31, 7, 17, 24, 49, 8, 20, 29, 26, 12, 26, 41, 23, 21, 24, 5, 14, 30, 9, 16, 28, 16, 45, 37, 11, 24, 25, 3, 34, 49, 32, 62, 16, 45, 27, 27, 24, 5, 1, 20, 19, 12, 18, 40, 41, 7, 27, 24, 59, 4, 34, 39, 12, 18, 46, 35, 7, 41, 28, 5, 42, 30, 33, 52, 18, 36, 21, 13, 21, 24, 5, 3, 30, 33, 6, 18, 16, 21, 7, 47, 24, 69, 22, 34, 49, 22, 18, 26, 11, 7, 27, 24, 39, 1, 20, 19, 12, 1, 16, 25, 7, 11, 18, 5, 9, 54, 13, 22, 32, 36, 31, 7, 11, 38, 5, 10, 24, 43, 26, 32, 26, 21, 43, 21, 24, 5, 14, 30, 49, 56, 18, 20, 21, 27, 37, 14, 5, 4, 34, 49, 22, 28, 16, 11, 23, 27, 24, 5, 1, 20, 19, 12, 18, 1, 11, 23, 17, 4, 45, 16, 54, 39, 32, 52, 20, 11, 23, 17, 38, 15, 6, 54, 29, 26, 18, 20, 11, 23, 17, 24, 35, 2, 30, 43, 32, 28, 20, 11, 53, 17, 34, 25, 10, 44, 19, 22, 18, 20, 11, 23, 17, 34, 39, 1, 20, 19, 12, 18, 1, 20, 19, 12, 18, 19, 1, 10, 29, 22, 32, 16, 5, 3, 47, 18, 15, 1, 20, 9, 2, 28, 26, 21, 13, 31, 24, 15, 1, 4, 23, 2, 18, 46, 21, 17, 51, 14, 15, 1, 24, 19, 2, 8, 10, 11, 43, 27, 24, 5, 7, 10, 13, 42, 18, 20, 1, 23, 17, 4, 49, 9, 30, 13, 22, 22, 6, 11, 7, 17, 4, 15, 8, 20, 53, 26, 12, 36, 11, 47, 41, 4, 39, 2, 30, 13, 22, 58, 36, 11, 37, 27, 4, 25, 8, 30, 19, 26, 28, 16, 45, 47, 17, 24, 39, 5, 30, 9, 36, 12, 20, 11, 23, 17, 4, 39, 28, 30, 13, 32, 28, 20, 75, 33, 47, 4, 15, 28, 30, 13, 56, 28, 36, 21, 13, 21, 24, 5, 2, 30, 33, 6, 28, 16, 21, 23, 27, 48, 25, 7, 24, 19, 22, 28, 16, 25, 23, 11, 34, 25, 4, 40, 9, 22, 8, 20, 11, 1, 17, 4, 15, 13, 40, 29, 22, 8, 10, 15, 23, 27, 4, 15, 7, 44, 39, 36, 72, 10, 21, 23, 41, 24, 15, 2, 30, 33, 6, 48, 36, 31, 27, 61, 4, 15, 10, 44, 33, 26, 28, 26, 25, 23, 17, 4, 55, 12, 10, 33, 42, 8, 20, 11, 23, 17, 4, 39, 10, 40, 33, 6, 42, 26, 31, 37, 17, 58, 39, 3, 10, 33, 6, 38, 26, 11, 23, 17, 88, 45, 12, 34, 33, 6, 48, 40, 21, 27, 17, 4, 25, 41, 30, 29, 6, 32, 26, 51, 23, 17, 24, 35, 2, 20, 19, 12, 18, 20, 11, 23, 1, 4, 19, 2, 10, 29, 22, 32, 16, 5, 3, 17, 18, 15, 2, 20, 9, 6, 28, 46, 25, 23, 17, 68, 69, 21, 40, 33, 6, 48, 50, 21, 27, 27, 24, 25, 15, 10, 29, 6, 12, 26, 25, 23, 27, 38, 25, 10, 10, 9, 6, 28, 20, 11, 23, 17, 4, 15, 20, 24, 9, 6, 42, 10, 25, 17, 51, 4, 15, 8, 20, 53, 26, 12, 30, 21, 37, 31, 4, 35, 25, 30, 33, 6, 48, 10, 21, 37, 27, 4, 35, 9, 20, 23, 6, 42, 56, 25, 23, 31, 4, 25, 5, 20, 9, 42, 12, 20, 11, 23, 17, 1, 65, 13, 20, 29, 42, 48, 36, 55, 33, 17, 28, 19, 8, 20, 29, 26, 48, 36, 21, 13, 21, 24, 5, 3, 30, 33, 6, 48, 16, 21, 23, 27, 34, 15, 15, 10, 53, 22, 48, 26, 25, 23, 17, 58, 35, 6, 14, 53, 42, 48, 20, 11, 23, 17, 4, 20]
  have table : ∀ x : Fin 1001, let u := (dad^[times.getD x.val 0]) x.val
      u = 0 ∨ u = 1 ∨ u = 5 := by decide +kernel
  exact ⟨times.getD n 0, table ⟨n, by omega⟩⟩

/-- A bounded orbit is eventually periodic. -/
theorem bounded_cycle {J : ℕ → ℕ} (n B : ℕ) (hb : ∀ i : ℕ, J^[i] n ≤ B) :
    ∃ a r : ℕ, 0 < r ∧ J^[r] (J^[a] n) = J^[a] n := by
  let f (i : ℕ) : Fin (B + 1) := ⟨J^[i] n, by have := hb i; omega⟩
  have ne := not_injective_infinite_finite f
  simp only [Function.Injective, not_forall] at ne
  obtain ⟨a, b, eqn, diff⟩ := ne
  have ab : J^[a] n = J^[b] n := congrArg Fin.val eqn
  have finish {u v : ℕ} (uv : u < v) (eqn : J^[v] n = J^[u] n) :
      ∃ a r : ℕ, 0 < r ∧ J^[r] (J^[a] n) = J^[a] n := by
    refine ⟨u, v - u, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel uv.le]
    exact eqn
  rcases lt_or_gt_of_ne diff with h | h
  · exact finish h ab.symm
  · exact finish h ab

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a323830.main := by
  intro h1 h2 n
  obtain ⟨B, hB⟩ := h2 n
  obtain ⟨a, r, hr, ha⟩ := bounded_cycle n B hB
  obtain ⟨i, hi⟩ := h1 (dad^[a] n) r hr ha
  obtain ⟨k, hk⟩ := base (dad^[i] (dad^[a] n)) hi
  refine ⟨k + (i + a), ?_⟩
  have hstep : (dad^[i + a]) n = dad^[i] (dad^[a] n) := by
    rw [Function.iterate_add_apply]
  rw [Function.iterate_add_apply, hstep]
  exact hk

end OMA.R_oeis_a323830_R1
