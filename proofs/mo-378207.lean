import OMAStatements.S_mo_378207
import Mathlib

/-!
Proof for mo-378207.
Part 1: the cost splits as a sum over coordinates and labels of mismatch counts, and each summand is
minimised independently by the majority bit, giving the minority counts.
Part 2: in the 5-cube, X = {e1, e2, e3, e4, 11101} and Y = {11000, 10100, 00000, 01100, 10011} have
the same distance matrix (all distances among the first four are 2; the last point is at distances
2, 2, 2, 4 from them). X splits as {e1..e4} | {11101} with cost 4, while every partition of Y costs
at least 5 (checked over all 32 partitions via the minority-count lower bound).
-/

open OMA.S_mo_378207

namespace OMA.P378207

theorem cost_eq {n m : ℕ} (X : Fin m → Fin n → Bool) (part : Fin m → Bool)
    (c : Bool → Fin n → Bool) :
    cost X part c = ∑ j, (mismatches X part j false (c false j) +
      mismatches X part j true (c true j)) := by
  unfold cost OMA.S_mo_378207.dist mismatches
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : part i <;> simp

theorem part1 {n m : ℕ} (X : Fin m → Fin n → Bool) (part : Fin m → Bool) :
    (∃ c, cost X part c = minorityCost X part) ∧
      ∀ c, minorityCost X part ≤ cost X part c := by
  constructor
  · refine ⟨fun lab j => if mismatches X part j lab false ≤ mismatches X part j lab true
      then false else true, ?_⟩
    rw [cost_eq, minorityCost]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    · split_ifs with h
      · exact (min_eq_left h).symm
      · exact (min_eq_right (by omega)).symm
    · split_ifs with h
      · exact (min_eq_left h).symm
      · exact (min_eq_right (by omega)).symm
  · intro c
    rw [cost_eq, minorityCost]
    refine Finset.sum_le_sum fun j _ => add_le_add ?_ ?_
    · cases c false j
      · exact min_le_left _ _
      · exact min_le_right _ _
    · cases c true j
      · exact min_le_left _ _
      · exact min_le_right _ _

end OMA.P378207

namespace OMA.P378207

/-- The first configuration. -/
def X : Fin 5 → Fin 5 → Bool :=
  ![![true, false, false, false, false], ![false, true, false, false, false],
    ![false, false, true, false, false], ![false, false, false, true, false],
    ![true, true, true, false, true]]

/-- The second configuration, with the same distances. -/
def Y : Fin 5 → Fin 5 → Bool :=
  ![![true, true, false, false, false], ![true, false, true, false, false],
    ![false, false, false, false, false], ![false, true, true, false, false],
    ![true, false, false, true, true]]

/-- The partition of `X`. -/
def pX : Fin 5 → Bool := ![false, false, false, false, true]

/-- The centres for `X`. -/
def cX : Bool → Fin 5 → Bool := fun b =>
  if b then ![true, true, true, false, true] else ![false, false, false, false, false]

theorem X_inj : Function.Injective X := by decide +kernel

theorem Y_inj : Function.Injective Y := by decide +kernel

theorem XY_dist : ∀ i k, OMA.S_mo_378207.dist (X i) (X k) = OMA.S_mo_378207.dist (Y i) (Y k) := by
  decide +kernel

theorem pX_surj : Function.Surjective pX := by decide +kernel

theorem cost_X : cost X pX cX = 4 := by decide +kernel

theorem min_Y : ∀ part : Fin 5 → Bool, 4 < minorityCost Y part := by decide +kernel

end OMA.P378207

open OMA.P378207 in
theorem OMA.solution : type_of% @OMA.S_mo_378207.main := by
  refine ⟨fun n m X part => part1 X part, 5, 5, X, Y, X_inj, Y_inj, XY_dist, pX, cX, pX_surj, ?_⟩
  intro part' c'
  rw [cost_X]
  exact lt_of_lt_of_le (min_Y part') ((part1 Y part').2 c')
